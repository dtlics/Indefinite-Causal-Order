import Indefinite.LAppSequencesA

/-!
# Low-range sequence expansion: iterated Haar IBP, row filters and shortest sequence
(`LAppSequences`)

Tier C module `LAppSequences` (row `LAppSequences` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppSequencesA` (change alphabet `Change`, word grammar
`ValidWord` / `Closed` / `validWords` / `closedWords`, `closed_length_two`,
`closed_length_ge_four`, auxiliary-register change operators `stepOp` / `wordChainOp` /
`wordOpDistinct` / `rearrange` / `auxBlock` / `auxFilter`, row-filter norms) is imported and
re-exported; consumers (`LAppChangeOps`, `LAppLongTerms`, `LAppOrderedMass`, `LAppFixedMiddle`)
import this file only.

**Paper.**  Appendix C (`sections/locations.tex`), subsections `app:extract` and `app:sequences`,
and Appendix F (`sections/unequal.tex`, `app:separate`):
* Starting from `𝔼 ∑_{a,i,g,j} conj(X_{aj}) Y_{gi} f_{ai,gj}` (eq. `(eq:score)`), iterating
  Haar integration by parts `(eq:haaribp)` through unused hidden rows and `[L4]` differentiation
  expands the expected score into closed sequences (closing by differentiating the external
  `Y_{gi}`) plus an open remainder at depth `L` (`locations.tex` 96–120, 226–255).
* Eq. `(eq:shortest)` (`[L5]`): the unique closed sequence of length `2` (`[.fwdA, .revB]`) gives
  `h_A h_B (n / r_h)^3 𝔼 ∑_{s,t} ⟨Γ_{ts} (D_X)_R (D_Z)_{O_s} ψ_first, Γ_{st} (D_Y)_R ψ_second⟩`.
* Replacing distinct-row sums by independent random row filters `D̃_M = H_M† diag(z_k) H_M`
  (`LAppRowWeights.rowFilter`) puts every closed term and every open remainder term directly in
  the operator form `wordOpDistinct` / `rearrange` / `auxBlock` bounded by `LAppChangeOps`,
  `LAppLongTerms` and `LAppFixedMiddle`.
* The expansion is parameterized by a valid initial slot mask `baseCfg` (`ValidBaseCfg`, covering
  both the full cross block `fun _ => .full` and the activation-string slices `actCfg P A` of
  `unequal.tex` `[S4]`) and works both at fixed terminal rotations `UV` (for fixed error,
  `UV = (1, 1)` over `TC.haarTriple`) and integrated over `LC.mu1 k κ`.

**Plan.**  Tier C outline Part 5.7 (row `LAppSequences`: imports `LAppExtract`,
`LAppRowWeights`; consumer `LAppChangeOps`), Part 3.2 (split rule), R5 (two-list from the start);
lower-bound appendix outline §1.B `[L5]`, `[L10]`, §2.B `[L5]`, `[L10]`, and §5.3 entry
`LAppSequences` (`Change`, `Closed`, `closedWords`, `score_expansion`, `closed_length_two`,
`closed_length_ge_four`, `seqTerm_shortest`).

## Contents

* **Masked score and sequence terms:**
  * `maskScore` (with `maskScore_full : maskScore ... (fun _ => .full) θ = psiScore ... θ` and
    `psiScore_eq_sum_act`);
  * `closedTermIntegrand`, `openTermIntegrand` (using `wordOpDistinct`, `rearrange`, `auxBlock`,
    `rowFiltersOf`), their row-weight expectations `closedTermInner`, `openTermInner`;
  * Fixed-`UV` Haar-triple terms `seqTermFixedUV`, `openTermFixedUV`, `seqRemainderFixedUV` (used
    directly by the fixed-error track `LAppFixedMiddle` at `UV = (1, 1)`);
  * Full-ensemble `LC.mu1` terms **`seqTerm`**, `openTerm`, **`seqRemainder`**.
* **Polynomial distinct-row bridge:** `stepTagMat`, `stepsList`, `validRowTuples`,
  `validClosedRowTuples`, `openAccPoly`, `openWordPolySum`, `closedWordPolySum`, with
  `openTermInner_eq_poly`, `closedTermInner_eq_poly`, `continuous_openTermInner`,
  `continuous_closedTermInner`, `openTermFixedUV_nil`, and the one-step IBP recurrence
  `openTermFixedUV_step`.
* **Exact sequence expansion (`score_expansion`):**
  * `score_expansion_fixedUV` and **`score_expansion`** (valid for any `L` with
    `(L + 1) / 2 ≤ Fintype.card κ`, `ηA, ηB ∈ [0, 1)`, and any `ValidBaseCfg P baseCfg`);
  * Specializations `score_expansion_full`, `score_expansion_fixedUV_full`, `score_expansion_act`,
    `score_expansion_split_fixedUV`, `score_expansion_split`, and real-part forms
    `re_score_expansion_full`, `re_score_expansion_fixedUV_full`.
* **Shortest closed sequence (`[L5]`, eq. `(eq:shortest)`):**
  * `seqTerm_shortest_fixedUV` and **`seqTerm_shortest`** (for general `ValidBaseCfg`);
  * Specializations `seqTerm_shortest_full`, `seqTerm_shortest_fixedUV_full`,
    `seqTerm_shortest_act`, and real-part forms `re_seqTerm_shortest_full`,
    `re_seqTerm_shortest_fixedUV_full`, `re_seqTerm_shortest_act`.

## Proof routes

* `openTermInner_eq_poly`, `closedTermInner_eq_poly`: expand `wordOpDistinct` and `wordChainOp`
  as multilinear maps in `D : Fin m → CMatrix (Dat k)` (resp. `Fin (m + 1)`), apply
  `LAppRowWeights.integral_multilinear_rowFilter`, then match each fixed `(s, rows)` term with
  `openAccPoly` by induction on `w` using `eval_crossPoly`, `crossWith_eq_inner` and
  `liftFREnv_rearrange_eq_sum`.
* `continuous_openTermInner`, `continuous_closedTermInner`: apply
  `LAppRowWeights.integral_multilinear_rowFilter` (which needs no `η` hypothesis) to write the
  inner integral as a finite sum of continuous functions of `θ` (`TC.continuous_hiddenRows`,
  `continuous_ψ`).
* `openTermFixedUV_nil`: `wordOpDistinct_nil`, `auxBlock` of `1`, `basePsiMask` Hermiticity &
  idempotence, `crossWith_eq_inner`, and `rowWeightPi` probability mass `1`.
* `openTermFixedUV_step`: rewrite `openTermFixedUV` via `openTermInner_eq_poly`; for each
  `(s, rows, a, i, g, j, p₁, p₂)`, average `ibp_mat_poly (pendingMat w) p₁ p₂ hr` over the
  `r_h - usedCount w (pendingMat w)` unused rows `hr` (`AvoidsRow` and `RowOnlyLeading` follow
  from `crossPoly_avoidsRow`, `crossPoly_rowOnlyLeading`, `rowFactorPoly_avoidsRow`,
  `rowFactorPoly_rowOnlyLeading` and injectivity of `rows`); differentiate `X (varEntY g i) *
  openAccPoly` using `MvPolynomial.pderiv_mul`, `pderiv_visible_rowFactorPoly` and
  `pderiv_X/Y/Z_crossPoly`; reassemble the distinct-row sum by `sum_distinct_rows_snoc` and the
  denominators by `rowDenomOpen_concat` / `rowDenomClosed_eq`.
* `score_expansion_fixedUV`: induction on `L` from `openTermFixedUV_nil` and
  `openTermFixedUV_step` summed over `validWords L` (`usedCount_pendingMat_lt`,
  `closedWords_succ`, `disjoint_closedWords_closedWordsOfLen`).
* `score_expansion`: lift `score_expansion_fixedUV` via `integral_mu1_eq_iterated` using
  `continuous_openTermInner` and `continuous_closedTermInner`.
* `seqTerm_shortest_fixedUV`: apply `integral_multilinear_rowFilter_of_injective` on `[.fwdA,
  .revB]` (matrices `.X, .Z, .Y` are pairwise distinct), unfold `wordOpDistinct` over
  `openSlots P baseCfg false × openSlots P baseCfg true`, rewrite with `liftFREnv_rearrange_eq_sum`,
  `crossWith_eq_inner` and `shortest_pair_mask_eq_inner_Γ`, and simplify `seqScalarClosed_shortest`.
* `seqTerm_shortest`: lift `seqTerm_shortest_fixedUV` via `integral_mu1_eq_iterated`.

Private helpers go in the namespace `Indefinite.LApp.LAppSequencesAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open MeasureTheory Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Masked score and row-filter sequence terms -/

section Terms

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Masked circuit score `∑_{a,i,g,j} star(X_{aj}) Y_{gi} crossWith (toLabOp ∘ baseCfg) (a,i) (g,j)`.
At `baseCfg = fun _ => .full` this equals `psiScore`; at `baseCfg = actCfg P A` it is the
activation-string slice of `unequal.tex` `[S4]`. -/
def maskScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (θ : LC.Theta1 k κ) : ℂ :=
  ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
    star (θ.X a j) * θ.Y g i *
      crossWith P S pA ηA pB ηB r θ (fun s => (baseCfg s).toLabOp κ) (a, i) (g, j)

theorem maskScore_full (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) :
    maskScore P S pA ηA pB ηB r (fun _ => .full) θ = psiScore P S pA ηA pB ηB r θ := by
  simp only [maskScore, psiScore, SlotInsert.toLabOp, crossWith_one_eq_psiCross]

/-- Activation-string decomposition of `psiScore` (`unequal.tex` `[S4]`). -/
theorem psiScore_eq_sum_act (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    psiScore P S pA ηA pB ηB r θ =
      ∑ A ∈ (slotsB P).powerset, maskScore P S pA ηA pB ηB r (actCfg P A) θ := by
  simp only [psiScore, maskScore]
  simp_rw [psiCross_eq_sum_act P S hηA hηB θ, Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := (slotsB P).powerset)]

/-- Pointwise (in `θ` and row-weight angles `θ_row`) integrand of a closed sequence `w` in the
row-filter operator form (`locations.tex` lines 238–244). -/
def closedTermIntegrand (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (θ : LC.Theta1 k κ) (θ_row : HiddenMat × κ → ℝ) : ℂ :=
  star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
    (liftFREnv P k κ
      (rearrange
        (auxFilter P k κ (rowFiltersOf θ.1 θ_row .Y) *
          wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row))) *ᵥ
      (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ))

/-- Pointwise (in `θ` and row-weight angles `θ_row`) integrand of an open sequence `w` (six free
indices `a, i, g, j, p₁, p₂`, `locations.tex` line 246). -/
def openTermIntegrand (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change)
    (θ : LC.Theta1 k κ) (θ_row : HiddenMat × κ → ℝ) : ℂ :=
  ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
    ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k,
      star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂) * θ.Y g i *
        (star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
          (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ
              (auxBlock (wordOpDistinct P k κ baseCfg w (rowFiltersOf θ.1 θ_row))
                (p₁, p₂) (a, j))) *ᵥ
           (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)))

/-- Row-weight expectation `𝔼_{θ_row}` of `closedTermIntegrand` at fixed `θ`. -/
def closedTermInner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) (θ : LC.Theta1 k κ) : ℂ :=
  ∫ θ_row, closedTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row ∂rowWeightPi (HiddenMat × κ)

/-- Row-weight expectation `𝔼_{θ_row}` of `openTermIntegrand` at fixed `θ`. -/
def openTermInner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) (θ : LC.Theta1 k κ) : ℂ :=
  ∫ θ_row, openTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row ∂rowWeightPi (HiddenMat × κ)

variable (κ) in
/-- Closed-sequence contribution at fixed terminal pairs `UV` (integrated over `TC.haarTriple`,
used both as the inner integral of `seqTerm` and directly at `UV = (1, 1)` for fixed error). -/
def seqTermFixedUV (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : ℂ :=
  ((seqScalarClosed ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
    ∫ t, closedTermInner P S pA ηA pB ηB r baseCfg w (t, UV) ∂TC.haarTriple (TC.Dat k) κ

variable (κ) in
/-- Open-sequence contribution at fixed terminal pairs `UV` (integrated over `TC.haarTriple`). -/
def openTermFixedUV (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : ℂ :=
  ((seqScalarOpen ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
    ∫ t, openTermInner P S pA ηA pB ηB r baseCfg w (t, UV) ∂TC.haarTriple (TC.Dat k) κ

variable (κ) in
/-- Open remainder after `L` changes at fixed terminal pairs `UV`. -/
def seqRemainderFixedUV (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (baseCfg : Fin P.L → SlotInsert k)
    (L : ℕ) : ℂ :=
  ∑ w ∈ validWords L, openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w

variable (κ) in
/-- **Plan `seqTerm`**: closed-sequence contribution integrated over `LC.mu1 k κ`. -/
def seqTerm (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : ℂ :=
  ((seqScalarClosed ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
    ∫ θ, closedTermInner P S pA ηA pB ηB r baseCfg w θ ∂LC.mu1 k κ

variable (κ) in
/-- Open-sequence contribution integrated over `LC.mu1 k κ`. -/
def openTerm (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : ℂ :=
  ((seqScalarOpen ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
    ∫ θ, openTermInner P S pA ηA pB ηB r baseCfg w θ ∂LC.mu1 k κ

variable (κ) in
/-- **Plan `seqRemainder`**: open remainder after `L` changes integrated over `LC.mu1 k κ`. -/
def seqRemainder (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (L : ℕ) : ℂ :=
  ∑ w ∈ validWords L, openTerm P κ S pA ηA pB ηB r baseCfg w

end Terms

/-! ### Polynomial distinct-row bridge and one-step IBP recurrence -/

section PolyBridge

/-- Single-slot tag transition matrix inserted by change `c` given incoming row `p₁`, IBP column
index `mid` and outgoing pending indices `(q₁, q₂)` (matching `pderiv_X/Y/Z_crossPoly`). -/
def stepTagMat {k : ℕ} : Change → TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → CMatrix (TagLab k)
  | .fwdA, p₁, mid, q₁, q₂ => fwdTagMat mid q₂ q₁ p₁
  | .fwdB, p₁, mid, q₁, q₂ => fwdTagMat mid q₁ q₂ p₁
  | .revA, p₁, mid, q₁, q₂ => revTagMat p₁ q₁ q₂ mid
  | .revB, p₁, mid, q₁, q₂ => revTagMat mid q₁ q₂ p₁

/-- Bundle a word `w`, slot tuple `s` and row tuple `rows` into a step list. -/
def stepsList {L : ℕ} {κ : Type} (w : List Change)
    (s : Fin w.length → Fin L) (rows : Fin w.length → κ) : List (Change × Fin L × κ) :=
  List.ofFn fun q : Fin w.length => (w[q], s q, rows q)

/-- Hidden-row tuples `rows : Fin w.length → κ` that never reuse a row of the same matrix. -/
def validRowTuples (κ : Type) [Fintype κ] [DecidableEq κ] (w : List Change) :
    Finset (Fin w.length → κ) :=
  Finset.univ.filter fun rows =>
    Function.Injective fun q : Fin w.length => (w[q].inMat, rows q)

/-- Hidden-row tuples `rows : Fin (w.length + 1) → κ` for a closed word `w` (the last entry is
the closure row of `Y`), never reusing a row of the same matrix. -/
def validClosedRowTuples (κ : Type) [Fintype κ] [DecidableEq κ] (w : List Change) :
    Finset (Fin (w.length + 1) → κ) :=
  Finset.univ.filter fun rows =>
    Function.Injective fun q : Fin (w.length + 1) =>
      (Fin.snoc (α := fun _ => HiddenMat) (fun p : Fin w.length => w[p].inMat) .Y q, rows q)

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Recursive polynomial accumulator along a step list `(c, s, r)` for fixed outer `(a, i, g, j)`,
current slot configuration `cfg`, incoming pending `(p₁, p₂)` and target pending `(q₁, q₂)`. -/
def openAccPoly (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (a i g j : TC.Dat k) :
    List (Change × Fin P.L × κ) → (Fin P.L → SlotInsert k) → TC.Dat k → TC.Dat k →
      TC.Dat k → TC.Dat k → MvPolynomial (HiddenVar k κ) ℂ
  | [], cfg, p₁, p₂, q₁, q₂ =>
      if p₁ = q₁ ∧ p₂ = q₂ then
        crossPoly P S pA ηA pB ηB r UV cfg (a, i) (g, j)
      else 0
  | (c, s, hr) :: rest, cfg, p₁, p₂, q₁, q₂ =>
      ∑ mid : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        MvPolynomial.C (changeScale (if c.box then ηB else ηA) : ℂ) *
          rowFactorPoly c.inMat hr p₂ mid *
          openAccPoly S pA ηA pB ηB r UV a i g j rest
            (Function.update cfg s (.tagged (stepTagMat c p₁ mid u v))) u v q₁ q₂

variable (κ) in
/-- Distinct-row polynomial representation of `changeFactor * openTermInner`. -/
def openWordPolySum (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : MvPolynomial (HiddenVar k κ) ℂ :=
  ∑ s ∈ validSlotTuples P baseCfg w,
    ∑ rows ∈ validRowTuples κ w,
      ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
        ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k,
          MvPolynomial.X (varCnj (pendingMat w) (.inl p₁) (.inl p₂)) *
            MvPolynomial.X (varEntY g i) *
            openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂

variable (κ) in
/-- Distinct-row polynomial representation of `changeFactor * closedTermInner`. -/
def closedWordPolySum (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) : MvPolynomial (HiddenVar k κ) ℂ :=
  ∑ s ∈ validSlotTuples P baseCfg w,
    ∑ rows ∈ validClosedRowTuples κ w,
      ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k, ∑ p₂ : TC.Dat k,
        rowFactorPoly .Y (rows (Fin.last w.length)) p₂ i *
          openAccPoly P S pA ηA pB ηB r UV a i g j
            (stepsList w s (Fin.init rows)) baseCfg a j g p₂

namespace LAppSequencesAux

private theorem mem_nextWords_iff {u w : List Change} :
    w ∈ nextWords u ↔ ∃ c : Change, w = u ++ [c] ∧ c.inMat = pendingMat u := by
  unfold nextWords
  cases hp : pendingMat u <;> simp only [Finset.mem_singleton, Finset.mem_insert]
  · constructor
    · rintro rfl; exact ⟨.fwdA, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩; rw [Change.eq_fwdA_of_inMat_X hc]
  · constructor
    · rintro rfl; exact ⟨.fwdB, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩; rw [Change.eq_fwdB_of_inMat_Y hc]
  · constructor
    · rintro (rfl | rfl)
      · exact ⟨.revA, rfl, rfl⟩
      · exact ⟨.revB, rfl, rfl⟩
    · rintro ⟨c, rfl, hc⟩
      cases c <;> simp [Change.inMat] at hc ⊢

private theorem liftEnv_zero {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ] :
    liftEnv P k κ 0 = 0 := by
  ext ω' ω; simp [liftEnv]

private theorem liftEnv_smul {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (c : ℂ) (A : CMatrix (LowEnv P k κ)) :
    liftEnv P k κ (c • A) = c • liftEnv P k κ A := by
  ext ω' ω; simp only [liftEnv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem liftEnv_sum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {ι : Type*} (S' : Finset ι) (f : ι → CMatrix (LowEnv P k κ)) :
    liftEnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftEnv P k κ (f x) := by
  ext ω' ω; simp only [liftEnv, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp

private theorem liftFREnv_sum {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {ι : Type*} (S' : Finset ι) (f : ι → CMatrix (AuxEnv P k κ)) :
    liftFREnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftFREnv P k κ (f x) := by
  ext ω' ω; simp only [liftFREnv, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp

private theorem rearrange_sum {k : ℕ} {E : Type*} {ι : Type*}
    (S' : Finset ι) (f : ι → CMatrix (Aux k × E)) :
    rearrange (∑ x ∈ S', f x) = ∑ x ∈ S', rearrange (f x) := by
  ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩; simp [rearrange, Matrix.sum_apply]

private theorem auxBlock_sum {k : ℕ} {E : Type*} {ι : Type*}
    (S' : Finset ι) (f : ι → CMatrix (Aux k × E)) (p q : Aux k) :
    auxBlock (∑ x ∈ S', f x) p q = ∑ x ∈ S', auxBlock (f x) p q := by
  ext e' e; simp [auxBlock, Matrix.sum_apply]

private def slotEntry {k : ℕ} {κ : Type} (b : Bool) (Q : CMatrix (LC.Lab1 k κ))
    (x y : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : ℂ :=
  match b, x, y with
  | false, some (.inl l'), some (.inl l) => Q l' l
  | true, some (.inr l'), some (.inr l) => Q l' l
  | _, _, _ => 0

private theorem sum_slotEntry_mul {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (Q₁ Q₂ : CMatrix (LC.Lab1 k κ))
    (x y : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    ∑ m : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ), slotEntry b Q₁ x m * slotEntry b Q₂ m y =
      slotEntry b (Q₁ * Q₂) x y := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  cases b <;> cases x <;> cases y <;> simp [slotEntry]
  all_goals rename_i u v; cases u <;> cases v <;> simp [slotEntry, Matrix.mul_apply]

private theorem validBaseCfg_toLabOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) (s : Fin P.L) :
    (baseCfg s).toLabOp κ = 1 ∨ (baseCfg s).toLabOp κ = LC.activeProj ∨
      (baseCfg s).toLabOp κ = LC.idleProj := by
  rcases hBase s with h | h | h <;> simp [h, SlotInsert.toLabOp]

private theorem labOp_isHermitian_of_valid {k : ℕ} {κ : Type} [DecidableEq κ]
    {Q : CMatrix (LC.Lab1 k κ)} (h : Q = 1 ∨ Q = LC.activeProj ∨ Q = LC.idleProj) :
    Q.IsHermitian := by
  rcases h with rfl | rfl | rfl
  · exact Matrix.isHermitian_one
  · rw [LC.activeProj]
    exact Matrix.isHermitian_one.sub (by
      rw [LC.idleProj, Matrix.IsHermitian, Matrix.conjTranspose_single, star_one])
  · rw [LC.idleProj, Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]

private theorem labOp_mul_self_of_valid {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {Q : CMatrix (LC.Lab1 k κ)} (h : Q = 1 ∨ Q = LC.activeProj ∨ Q = LC.idleProj) :
    Q * Q = Q := by
  have hidle : (LC.idleProj : CMatrix (LC.Lab1 k κ)) * LC.idleProj = LC.idleProj := by
    simp [LC.idleProj, Matrix.single_mul_single_same]
  rcases h with rfl | rfl | rfl
  · exact Matrix.one_mul 1
  · rw [LC.activeProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidle]
    abel
  · exact hidle

private theorem labOp_mul_liftTagOp {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {Q : CMatrix (LC.Lab1 k κ)} (h : Q = 1 ∨ Q = LC.activeProj) (M : CMatrix (TagLab k)) :
    Q * liftTagOp κ M = liftTagOp κ M := by
  rcases h with rfl | rfl
  · exact Matrix.one_mul _
  · rw [LC.activeProj, Matrix.sub_mul, Matrix.one_mul]
    have h0 : (LC.idleProj : CMatrix (LC.Lab1 k κ)) * liftTagOp κ M = 0 := by
      ext l' l
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [LC.idleProj, Matrix.single_apply, liftTagOp, Matrix.of_apply]
      split_ifs with h1
      · rcases h1 with ⟨rfl, rfl⟩; simp [TagLab.ofLab1?]
      · simp
    rw [h0, sub_zero]

private theorem liftTagOp_mul_labOp {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {Q : CMatrix (LC.Lab1 k κ)} (h : Q = 1 ∨ Q = LC.activeProj) (M : CMatrix (TagLab k)) :
    liftTagOp κ M * Q = liftTagOp κ M := by
  rcases h with rfl | rfl
  · exact Matrix.mul_one _
  · rw [LC.activeProj, Matrix.mul_sub, Matrix.mul_one]
    have h0 : liftTagOp κ M * (LC.idleProj : CMatrix (LC.Lab1 k κ)) = 0 := by
      ext l' l
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [LC.idleProj, Matrix.single_apply, liftTagOp, Matrix.of_apply]
      split_ifs with h1
      · rcases h1 with ⟨rfl, rfl⟩; cases TagLab.ofLab1? l' <;> simp [TagLab.ofLab1?]
      · simp
    rw [h0, sub_zero]

private theorem labOp_open_of_isOpen {k : ℕ} {κ : Type} [DecidableEq κ]
    {ins : SlotInsert k} (hv : ins = .full ∨ ins = .active ∨ ins = .idle)
    (ho : ins.isOpen = true) :
    ins.toLabOp κ = 1 ∨ ins.toLabOp κ = LC.activeProj := by
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [SlotInsert.isOpen] at ho

private theorem baseEnvMask_isHermitian {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    (baseEnvMask P κ baseCfg).IsHermitian := by
  ext e' e
  simp only [baseEnvMask, envMaskOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hH := labOp_isHermitian_of_valid (validBaseCfg_toLabOp P (κ := κ) hBase s)
  cases P.pattern s <;> cases e' s <;> cases e s <;> try simp only [star_zero]
  all_goals try (rename_i x y; cases x <;> cases y <;> try simp only [star_zero])
  · exact congrFun (congrFun hH _) _
  · exact congrFun (congrFun hH _) _

private theorem envMaskOp_mul {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q₁ Q₂ : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    envMaskOp P Q₁ * envMaskOp P Q₂ = envMaskOp P fun s => Q₁ s * Q₂ s := by
  ext e' e
  change ∑ m : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
      (∏ s : Fin P.L, slotEntry (P.pattern s) (Q₁ s) (e' s) (m s)) *
        (∏ s : Fin P.L, slotEntry (P.pattern s) (Q₂ s) (m s) (e s)) =
    ∏ s : Fin P.L, slotEntry (P.pattern s) (Q₁ s * Q₂ s) (e' s) (e s)
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s x =>
    slotEntry (P.pattern s) (Q₁ s) (e' s) x * slotEntry (P.pattern s) (Q₂ s) x (e s))]
  exact Finset.prod_congr rfl fun s _ => sum_slotEntry_mul (P.pattern s) (Q₁ s) (Q₂ s) (e' s) (e s)

private theorem envSlotOp_mul_envMaskOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (M : CMatrix (LC.Lab1 k κ)) (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) :
    envSlotOp P s M * envMaskOp P Q = envMaskOp P (Function.update Q s (M * Q s)) := by
  ext e' e
  rw [Matrix.mul_apply]
  have hsub :
      ∑ m : LowEnv P k κ, envSlotOp P s M e' m * envMaskOp P Q m e =
        ∑ m ∈ Finset.univ.image (Function.update e' s),
          envSlotOp P s M e' m * envMaskOp P Q m e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    have hne : ¬ ∀ s' : Fin P.L, s' ≠ s → e' s' = m s' := fun h => by
      apply hm
      refine Finset.mem_image.mpr ⟨m s, Finset.mem_univ _, ?_⟩
      funext r
      by_cases hr : r = s
      · subst hr; simp
      · simp [Function.update_of_ne hr, h r hr]
    simp [envSlotOp, hne]
  have hinj : Function.Injective (Function.update e' s) := fun x y h => by
    simpa using congrFun h s
  rw [hsub, Finset.sum_image (fun x _ y _ h => hinj h)]
  have hterm : ∀ x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ),
      envSlotOp P s M e' (Function.update e' s x) *
          envMaskOp P Q (Function.update e' s x) e =
        (slotEntry (P.pattern s) M (e' s) x * slotEntry (P.pattern s) (Q s) x (e s)) *
          ∏ r ∈ Finset.univ.erase s, slotEntry (P.pattern r) (Q r) (e' r) (e r) := fun x => by
    have hcond : ∀ s' : Fin P.L, s' ≠ s → e' s' = Function.update e' s x s' :=
      fun s' hs' => (Function.update_of_ne hs' _ _).symm
    have hmask : envMaskOp P Q (Function.update e' s x) e =
        slotEntry (P.pattern s) (Q s) x (e s) *
          ∏ r ∈ Finset.univ.erase s, slotEntry (P.pattern r) (Q r) (e' r) (e r) := by
      change ∏ r : Fin P.L, slotEntry (P.pattern r) (Q r) (Function.update e' s x r) (e r) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    have hslot : envSlotOp P s M e' (Function.update e' s x) =
        slotEntry (P.pattern s) M (e' s) x := by
      change (if ∀ s' : Fin P.L, s' ≠ s → e' s' = Function.update e' s x s' then
        slotEntry (P.pattern s) M (e' s) (Function.update e' s x s) else 0) = _
      rw [if_pos hcond, Function.update_self]
    rw [hslot, hmask, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_slotEntry_mul]
  change _ = ∏ r : Fin P.L, slotEntry (P.pattern r) (Function.update Q s (M * Q s) r) (e' r) (e r)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

private theorem baseEnvMask_mul_self {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    baseEnvMask P κ baseCfg * baseEnvMask P κ baseCfg = baseEnvMask P κ baseCfg := by
  rw [baseEnvMask, envMaskOp_mul]
  congr 1; funext s
  exact labOp_mul_self_of_valid (validBaseCfg_toLabOp P (κ := κ) hBase s)

private theorem envMaskOp_commute_op1_out {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) (A : CMatrix (TC.Dat k)) :
    Commute (liftEnv P k κ (envMaskOp P Q)) ((psiRegs P k κ).op1 .out A) := by
  change liftEnv P k κ (envMaskOp P Q) * (psiRegs P k κ).op1 .out A =
    (psiRegs P k κ).op1 .out A * liftEnv P k κ (envMaskOp P Q)
  ext ω' ω
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases ω' with ⟨⟨⟨f', h'⟩, z'⟩, r', e'⟩
  rcases ω with ⟨⟨⟨f, h⟩, z⟩, r, e⟩
  let mid1 : PsiCfg P k κ := (((f', h), z), r, e)
  let mid2 : PsiCfg P k κ := (((f, h'), z'), r', e')
  have hout : ∀ (x y : PsiCfg P k κ),
      (psiRegs P k κ).op1 .out A x y =
        if x.1.1.2 = y.1.1.2 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 then A x.1.1.1 y.1.1.1 else 0 := by
    intro ⟨⟨⟨fx, hx⟩, zx⟩, rx, ex⟩ ⟨⟨⟨fy, hy⟩, zy⟩, ry, ey⟩
    rw [TC.Regs.op1_apply]
    cases hl : ((psiRegs P k κ).lens .out).link (((fx, hx), zx), rx, ex)
        (((fy, hy), zy), ry, ey) with
    | none =>
      simp only [Option.elim_none]
      symm; rw [if_neg]; rintro ⟨h1, h2, h3⟩
      cases h1; cases h2; cases h3
      have := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .out)
        (a := (((fx, hx), zx), rx, ex)) (a' := (((fy, hx), zx), rx, ex)) (v := fx) (v' := fy)).mpr
        ⟨rfl, rfl⟩
      rw [hl] at this; cases this
    | some p =>
      obtain ⟨v1, v2⟩ := p
      obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .out)).mp hl
      have hv1 : v1 = fx := Option.some.inj hg.symm
      subst hv1
      change (((v2, hx), zx), rx, ex) = (((fy, hy), zy), ry, ey) at hs
      cases hs
      simp
  rw [Finset.sum_eq_single mid1, Finset.sum_eq_single mid2]
  · simp only [liftEnv, hout, Matrix.of_apply, mid1, mid2, Prod.mk.injEq,
      true_and, and_true, ↓reduceIte, mul_comm]
  · intro x _ hx
    simp only [hout, liftEnv, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases x with ⟨⟨⟨fx, hx'⟩, zx⟩, rx, ex⟩
      dsimp only [mid2] at h1 h2 ⊢
      rcases h1 with ⟨rfl, rfl, h1r⟩
      rcases Prod.mk.inj h1r with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Prod.mk.inj h2.1).1 with ⟨rfl, _⟩
      rfl
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · intro hx; exact absurd (Finset.mem_univ _) hx
  · intro x _ hx
    simp only [hout, liftEnv, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases x with ⟨⟨⟨fx, hx'⟩, zx⟩, rx, ex⟩
      dsimp only [mid1] at h1 h2 ⊢
      rcases h2 with ⟨rfl, rfl, h2r⟩
      rcases Prod.mk.inj h2r with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Prod.mk.inj h1.1).1 with ⟨rfl, _⟩
      rfl
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · intro hx; exact absurd (Finset.mem_univ _) hx

private theorem envMaskOp_commute_op1_ref {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q : Fin P.L → CMatrix (LC.Lab1 k κ)) (A : CMatrix (TC.Dat k)) :
    Commute (liftEnv P k κ (envMaskOp P Q)) ((psiRegs P k κ).op1 .ref A) := by
  change liftEnv P k κ (envMaskOp P Q) * (psiRegs P k κ).op1 .ref A =
    (psiRegs P k κ).op1 .ref A * liftEnv P k κ (envMaskOp P Q)
  ext ω' ω
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases ω' with ⟨o', ⟨c', d', h''⟩, e'⟩
  rcases ω with ⟨o, ⟨c, d, h'''⟩, e⟩
  let mid1 : PsiCfg P k κ := (o, (c, d', h'''), e)
  let mid2 : PsiCfg P k κ := (o', (c', d, h''), e')
  have href : ∀ (x y : PsiCfg P k κ),
      (psiRegs P k κ).op1 .ref A x y =
        if x.1 = y.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.1.2.2 = y.2.1.2.2 ∧ x.2.2 = y.2.2 then
          A x.2.1.2.1 y.2.1.2.1
        else 0 := by
    intro ⟨ox, ⟨cx, dx, hx'⟩, ex⟩ ⟨oy, ⟨cy, dy, hy'⟩, ey⟩
    rw [TC.Regs.op1_apply]
    cases hl : ((psiRegs P k κ).lens .ref).link (ox, (cx, dx, hx'), ex)
        (oy, (cy, dy, hy'), ey) with
    | none =>
      simp only [Option.elim_none]
      symm; rw [if_neg]; rintro ⟨h1, h2, h3, h4⟩
      cases h1; cases h2; cases h3; cases h4
      have := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .ref)
        (a := (ox, (cx, dx, hx'), ex)) (a' := (ox, (cx, dy, hx'), ex)) (v := dx) (v' := dy)).mpr
        ⟨rfl, rfl⟩
      rw [hl] at this; cases this
    | some p =>
      obtain ⟨v1, v2⟩ := p
      obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff ((psiRegs P k κ).lawful .ref)).mp hl
      have hv1 : v1 = dx := Option.some.inj hg.symm
      subst hv1
      change (ox, (cx, v2, hx'), ex) = (oy, (cy, dy, hy'), ey) at hs
      cases hs
      simp
  rw [Finset.sum_eq_single mid1, Finset.sum_eq_single mid2]
  · simp only [liftEnv, href, Matrix.of_apply, mid1, mid2, Prod.mk.injEq,
      true_and, and_true, ↓reduceIte, mul_comm]
  · intro x _ hx
    simp only [href, liftEnv, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases x with ⟨ox, ⟨cx, dx, hx'⟩, ex⟩
      dsimp only [mid2] at h1 h2 ⊢
      rcases h1 with ⟨rfl, h1a, h1b, rfl⟩
      rcases h2 with ⟨_, h2r⟩
      rcases Prod.mk.inj h2r with ⟨_, h2b⟩
      rcases Prod.mk.inj h2b with ⟨rfl, _⟩
      subst h1a; subst h1b
      rfl
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · intro hx; exact absurd (Finset.mem_univ _) hx
  · intro x _ hx
    simp only [href, liftEnv, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hx
      rcases x with ⟨ox, ⟨cx, dx, hx'⟩, ex⟩
      dsimp only [mid1] at h1 h2 ⊢
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
      rcases Prod.mk.inj h1.2 with ⟨_, h1b⟩
      rcases Prod.mk.inj h1b with ⟨rfl, _⟩
      rfl
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · intro hx; exact absurd (Finset.mem_univ _) hx

private theorem masked_inner_eq_unmasked {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    (g a j i : TC.Dat k) (B : CMatrix (LowEnv P k κ)) (x y : PsiCfg P k κ → ℂ) :
    star (basePsiMask P κ baseCfg *ᵥ x) ⬝ᵥ
      (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        liftEnv P k κ B) *ᵥ (basePsiMask P κ baseCfg *ᵥ y)) =
    star x ⬝ᵥ
      (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        liftEnv P k κ (baseEnvMask P κ baseCfg * B * baseEnvMask P κ baseCfg)) *ᵥ y) := by
  have hH : (basePsiMask P κ baseCfg)ᴴ = basePsiMask P κ baseCfg := by
    rw [← liftEnv_baseEnvMask, liftEnv_conjTranspose, (baseEnvMask_isHermitian P hBase).eq]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  refine congrArg (fun M => star x ⬝ᵥ (M *ᵥ y)) ?_
  rw [show (basePsiMask P κ baseCfg)ᴴ = basePsiMask P κ baseCfg from hH]
  rw [← liftEnv_baseEnvMask P baseCfg]
  have hc1 := (envMaskOp_commute_op1_out P (fun s => (baseCfg s).toLabOp κ)
    (Matrix.single g a 1)).eq
  have hc2 := (envMaskOp_commute_op1_ref P (fun s => (baseCfg s).toLabOp κ)
    (Matrix.single j i 1)).eq
  change liftEnv P k κ (baseEnvMask P κ baseCfg) *
      ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        liftEnv P k κ B) *
      liftEnv P k κ (baseEnvMask P κ baseCfg) = _
  calc liftEnv P k κ (baseEnvMask P κ baseCfg) *
          ((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ B) *
          liftEnv P k κ (baseEnvMask P κ baseCfg)
      = (liftEnv P k κ (baseEnvMask P κ baseCfg) *
          (psiRegs P k κ).op1 .out (Matrix.single g a 1)) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          (liftEnv P k κ B * liftEnv P k κ (baseEnvMask P κ baseCfg)) := by
        simp only [Matrix.mul_assoc]
    _ = (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (liftEnv P k κ (baseEnvMask P κ baseCfg) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1)) *
          (liftEnv P k κ B * liftEnv P k κ (baseEnvMask P κ baseCfg)) := by
        rw [show liftEnv P k κ (baseEnvMask P κ baseCfg) *
            (psiRegs P k κ).op1 .out (Matrix.single g a 1) =
            (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
            liftEnv P k κ (baseEnvMask P κ baseCfg) from hc1]
        simp only [Matrix.mul_assoc]
    _ = (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          (liftEnv P k κ (baseEnvMask P κ baseCfg) * liftEnv P k κ B *
            liftEnv P k κ (baseEnvMask P κ baseCfg)) := by
        rw [show liftEnv P k κ (baseEnvMask P κ baseCfg) *
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) =
            (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
            liftEnv P k κ (baseEnvMask P κ baseCfg) from hc2]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← liftEnv_mul, ← liftEnv_mul]

private def auxFilterLin {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [DecidableEq κ] :
    CMatrix (TC.Dat k) →ₗ[ℂ] CMatrix (AuxEnv P k κ) where
  toFun M := auxFilter P k κ M
  map_add' M N := by
    ext ⟨⟨a', b'⟩, e'⟩ ⟨⟨a, b⟩, e⟩
    simp [auxFilter, Matrix.kroneckerMap_apply]; ring
  map_smul' c M := by
    ext ⟨⟨a', b'⟩, e'⟩ ⟨⟨a, b⟩, e⟩
    simp [auxFilter, Matrix.kroneckerMap_apply]; ring

private theorem listProdRev_ofFn_update_add {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (B D : Fin m → CMatrix α) (i : Fin m) (x y : CMatrix α),
      listProdRev (List.ofFn fun q : Fin m => B q * Function.update D i (x + y) q) =
        listProdRev (List.ofFn fun q : Fin m => B q * Function.update D i x q) +
          listProdRev (List.ofFn fun q : Fin m => B q * Function.update D i y q)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | m + 1, B, D, i, x, y => by
    cases i using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ, listProdRev, Function.update_self, mul_add]
      have heq : ∀ z, (fun q : Fin m => B q.succ * Function.update D 0 z q.succ) =
          fun q => B q.succ * D q.succ := fun z =>
        funext fun q => by simp [Function.update_of_ne (Fin.succ_ne_zero q)]
      rw [heq (x + y), heq x, heq y]
    | succ j =>
      simp only [List.ofFn_succ, listProdRev, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have hupd : ∀ z, (fun q : Fin m => B q.succ * Function.update D j.succ z q.succ) =
          fun q : Fin m => B q.succ * Function.update (fun r => D r.succ) j z q := by
        intro z; funext q
        by_cases hq : q = j
        · subst hq; simp
        · simp [hq]
      rw [hupd (x + y), hupd x, hupd y,
        listProdRev_ofFn_update_add m (fun q => B q.succ) (fun q => D q.succ) j x y, add_mul]

private theorem listProdRev_ofFn_update_smul {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (B D : Fin m → CMatrix α) (i : Fin m) (c : ℂ) (x : CMatrix α),
      listProdRev (List.ofFn fun q : Fin m => B q * Function.update D i (c • x) q) =
        c • listProdRev (List.ofFn fun q : Fin m => B q * Function.update D i x q)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | m + 1, B, D, i, c, x => by
    cases i using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ, listProdRev, Function.update_self, mul_smul_comm]
      have heq : ∀ z, (fun q : Fin m => B q.succ * Function.update D 0 z q.succ) =
          fun q => B q.succ * D q.succ := fun z =>
        funext fun q => by simp [Function.update_of_ne (Fin.succ_ne_zero q)]
      rw [heq (c • x), heq x]
    | succ j =>
      simp only [List.ofFn_succ, listProdRev, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have hupd : ∀ z, (fun q : Fin m => B q.succ * Function.update D j.succ z q.succ) =
          fun q : Fin m => B q.succ * Function.update (fun r => D r.succ) j z q := by
        intro z; funext q
        by_cases hq : q = j
        · subst hq; simp
        · simp [hq]
      rw [hupd (c • x), hupd x,
        listProdRev_ofFn_update_smul m (fun q => B q.succ) (fun q => D q.succ) j c x,
        Matrix.smul_mul]

private def listProdRevML {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (B : Fin m → CMatrix α) : MultilinearMap ℂ (fun _ : Fin m => CMatrix α) (CMatrix α) where
  toFun D := listProdRev (List.ofFn fun q : Fin m => B q * D q)
  map_update_add' D i x y := by convert listProdRev_ofFn_update_add m B D i x y
  map_update_smul' D i c x := by convert listProdRev_ofFn_update_smul m B D i c x

private theorem listProdRevML_apply {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (B D : Fin m → CMatrix α) :
    listProdRevML m B D = listProdRev (List.ofFn fun q : Fin m => B q * D q) := rfl

private def wordChainML {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [Fintype κ] [DecidableEq κ]
    (w : List Change) (s : Fin w.length → Fin P.L) :
    MultilinearMap ℂ (fun _ : Fin w.length => CMatrix (TC.Dat k)) (CMatrix (AuxEnv P k κ)) :=
  (listProdRevML w.length fun q => stepOp P k κ w[q] (s q)).compLinearMap
    fun _ => auxFilterLin P κ

private def closedChainML {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [Fintype κ] [DecidableEq κ]
    (w : List Change) (s : Fin w.length → Fin P.L) :
    MultilinearMap ℂ (fun _ : Fin (w.length + 1) => CMatrix (TC.Dat k)) (CMatrix (AuxEnv P k κ)) :=
  (listProdRevML (w.length + 1)
    (Fin.snoc (α := fun _ => CMatrix (AuxEnv P k κ))
      (fun q : Fin w.length => stepOp P k κ w[q] (s q)) 1)).compLinearMap
    fun _ => auxFilterLin P κ

private theorem closedChainML_apply {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [Fintype κ] [DecidableEq κ]
    (w : List Change) (s : Fin w.length → Fin P.L)
    (Dm : Fin (w.length + 1) → CMatrix (TC.Dat k)) :
    closedChainML P κ w s Dm =
      auxFilter P k κ (Dm (Fin.last w.length)) *
        wordChainOp P k κ w s (Fin.init Dm) := by
  change listProdRev (List.ofFn fun q : Fin (w.length + 1) =>
    Fin.snoc (α := fun _ => CMatrix (AuxEnv P k κ))
      (fun p : Fin w.length => stepOp P k κ w[p] (s p)) 1 q * auxFilter P k κ (Dm q)) = _
  rw [List.ofFn_succ', List.concat_eq_append, listProdRev_concat]
  simp only [Fin.snoc_last, Matrix.one_mul, Fin.snoc_castSucc, wordChainOp, Fin.init]

private def openIntegrandLin {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) (θ : LC.Theta1 k κ) (s : Fin w.length → Fin P.L) :
    CMatrix (AuxEnv P k κ) →ₗ[ℂ] ℂ where
  toFun W :=
    ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
      ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k,
        star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂) * θ.Y g i *
          (star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
            (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
              (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
              liftEnv P k κ (auxBlock W (p₁, p₂) (a, j))) *ᵥ
             (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)))
  map_add' W₁ W₂ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have ha : auxBlock (W₁ + W₂) (p₁, p₂) (a, j) =
        auxBlock W₁ (p₁, p₂) (a, j) + auxBlock W₂ (p₁, p₂) (a, j) := by
      ext e' e; rfl
    have hl : ∀ A B : CMatrix (LowEnv P k κ),
        liftEnv P k κ (A + B) = liftEnv P k κ A + liftEnv P k κ B := fun A B => by
      ext ω' ω; simp only [liftEnv, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
    rw [ha, hl, Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, mul_add]
  map_smul' c W := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hs : auxBlock (c • W) (p₁, p₂) (a, j) = c • auxBlock W (p₁, p₂) (a, j) := by
      ext e' e; rfl
    have hl : ∀ A : CMatrix (LowEnv P k κ),
        liftEnv P k κ (c • A) = c • liftEnv P k κ A := fun A => by
      ext ω' ω; simp only [liftEnv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hs, hl, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring

private def closedIntegrandLin {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (θ : LC.Theta1 k κ) : CMatrix (AuxEnv P k κ) →ₗ[ℂ] ℂ where
  toFun W :=
    star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
      (liftFREnv P k κ (rearrange W) *ᵥ
        (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ))
  map_add' W₁ W₂ := by
    have hr : rearrange (W₁ + W₂) = rearrange W₁ + rearrange W₂ := by ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩; rfl
    have hl : ∀ A B : CMatrix (AuxEnv P k κ),
        liftFREnv P k κ (A + B) = liftFREnv P k κ A + liftFREnv P k κ B := fun A B => by
      ext ω' ω; simp only [liftFREnv, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
    rw [hr, hl, Matrix.add_mulVec, dotProduct_add]
  map_smul' c W := by
    have hr : rearrange (c • W) = c • rearrange W := by ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩; rfl
    have hl : ∀ A : CMatrix (AuxEnv P k κ),
        liftFREnv P k κ (c • A) = c • liftFREnv P k κ A := fun A => by
      ext ω' ω; simp only [liftFREnv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hr, hl, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]

private theorem openTermInner_eq_sum_rows {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) (θ : LC.Theta1 k κ) :
    openTermInner P S pA ηA pB ηB r baseCfg w θ =
      ∑ s ∈ validSlotTuples P baseCfg w,
        ∑ rows ∈ validRowTuples κ w,
          openIntegrandLin P S pA ηA pB ηB r baseCfg w θ s
            (wordChainOp P k κ w s fun q =>
              defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q)) := by
  let T : MultilinearMap ℂ (fun _ : Fin w.length => CMatrix (TC.Dat k)) ℂ :=
    ∑ s ∈ validSlotTuples P baseCfg w,
      (openIntegrandLin P S pA ηA pB ηB r baseCfg w θ s).compMultilinearMap (wordChainML P κ w s)
  have heq : ∀ θ_row : HiddenMat × κ → ℝ,
      openTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row =
        T (fun q => rowFilter (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat))
          fun hr => θ_row (w[q].inMat, hr)) := by
    intro θ_row
    have haux : ∀ (S' : Finset (Fin w.length → Fin P.L))
        (f : (Fin w.length → Fin P.L) → CMatrix (AuxEnv P k κ)) (p q : Aux k),
        auxBlock (∑ x ∈ S', f x) p q = ∑ x ∈ S', auxBlock (f x) p q := by
      intro S' f p q; ext e' e; simp [auxBlock, Matrix.sum_apply]
    have hlift : ∀ (S' : Finset (Fin w.length → Fin P.L))
        (f : (Fin w.length → Fin P.L) → CMatrix (LowEnv P k κ)),
        liftEnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftEnv P k κ (f x) := by
      intro S' f; ext ω' ω
      simp only [liftEnv, Matrix.of_apply, Matrix.sum_apply]
      split_ifs <;> simp
    have hlhs :
        openTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row =
        ∑ s ∈ validSlotTuples P baseCfg w,
          openIntegrandLin P S pA ηA pB ηB r baseCfg w θ s
            (wordChainOp P k κ w s fun q =>
              rowFilter (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat))
                fun hr => θ_row (w[q].inMat, hr)) := by
      simp only [openTermIntegrand, openIntegrandLin, LinearMap.coe_mk, AddHom.coe_mk,
        wordOpDistinct, rowFiltersOf]
      conv_lhs =>
        arg 2; ext a; arg 2; ext i; arg 2; ext g; arg 2; ext j; arg 2; ext p₁; arg 2; ext p₂
        rw [haux, hlift, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext a; arg 2; ext i; arg 2; ext g; arg 2; ext j; arg 2; ext p₁; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; arg 2; ext i; arg 2; ext g; arg 2; ext j; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; arg 2; ext i; arg 2; ext g; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hlhs]
    simp only [T, MultilinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
      wordChainML, MultilinearMap.compLinearMap_apply, listProdRevML_apply,
      auxFilterLin, LinearMap.coe_mk, AddHom.coe_mk, wordChainOp]
  rw [openTermInner]
  simp_rw [heq]
  rw [integral_multilinear_rowFilter (fun q : Fin w.length => w[q].inMat)
    (fun m => TC.hiddenRows (hiddenMatOf θ.1 m)) T]
  simp only [validRowTuples, T, MultilinearMap.sum_apply,
    LinearMap.compMultilinearMap_apply, wordChainML, MultilinearMap.compLinearMap_apply,
    listProdRevML_apply, auxFilterLin, LinearMap.coe_mk, AddHom.coe_mk, wordChainOp]
  rw [Finset.sum_comm]

private theorem closedTermInner_eq_sum_rows {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (baseCfg : Fin P.L → SlotInsert k)
    (w : List Change) (θ : LC.Theta1 k κ) :
    closedTermInner P S pA ηA pB ηB r baseCfg w θ =
      ∑ s ∈ validSlotTuples P baseCfg w,
        ∑ rows ∈ validClosedRowTuples κ w,
          closedIntegrandLin P S pA ηA pB ηB r baseCfg θ
            (auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ.1 .Y))
                (rows (Fin.last w.length))) *
              wordChainOp P k κ w s fun q =>
                defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc)) := by
  let lab : Fin (w.length + 1) → HiddenMat :=
    Fin.snoc (α := fun _ => HiddenMat) (fun p : Fin w.length => w[p].inMat) .Y
  let T : MultilinearMap ℂ (fun _ : Fin (w.length + 1) => CMatrix (TC.Dat k)) ℂ :=
    ∑ s ∈ validSlotTuples P baseCfg w,
      (closedIntegrandLin P S pA ηA pB ηB r baseCfg θ).compMultilinearMap (closedChainML P κ w s)
  have heq : ∀ θ_row : HiddenMat × κ → ℝ,
      closedTermIntegrand P S pA ηA pB ηB r baseCfg w θ θ_row =
        T (fun q => rowFilter (TC.hiddenRows (hiddenMatOf θ.1 (lab q)))
          fun hr => θ_row (lab q, hr)) := by
    intro θ_row
    simp only [closedTermIntegrand, T, MultilinearMap.sum_apply,
      LinearMap.compMultilinearMap_apply, closedChainML_apply, rowFiltersOf, wordOpDistinct]
    rw [Matrix.mul_sum]
    have hr : ∀ (S' : Finset (Fin w.length → Fin P.L)) (f : (Fin w.length → Fin P.L) → CMatrix (AuxEnv P k κ)),
        rearrange (∑ x ∈ S', f x) = ∑ x ∈ S', rearrange (f x) := fun S' f => by
      ext ⟨⟨g, j⟩, e'⟩ ⟨⟨a, i⟩, e⟩; simp [rearrange, Matrix.sum_apply]
    have hl : ∀ (S' : Finset (Fin w.length → Fin P.L)) (f : (Fin w.length → Fin P.L) → CMatrix (AuxEnv P k κ)),
        liftFREnv P k κ (∑ x ∈ S', f x) = ∑ x ∈ S', liftFREnv P k κ (f x) := fun S' f => by
      ext ω' ω; simp only [liftFREnv, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp
    rw [hr, hl, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine congrArg (closedIntegrandLin P S pA ηA pB ηB r baseCfg θ) ?_
    rw [show lab (Fin.last w.length) = .Y from Fin.snoc_last _ _]
    refine congrArg (auxFilter P k κ (rowFilter (TC.hiddenRows (hiddenMatOf θ.1 .Y))
      fun hr => θ_row (.Y, hr)) * ·) ?_
    refine congrArg (wordChainOp P k κ w s) (funext fun q => ?_)
    have hlabq : lab q.castSucc = w[q].inMat := Fin.snoc_castSucc _ _ q
    change rowFilter (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (fun hr => θ_row (w[q].inMat, hr)) =
      rowFilter (TC.hiddenRows (hiddenMatOf θ.1 (lab q.castSucc))) (fun hr => θ_row (lab q.castSucc, hr))
    rw [hlabq]
  rw [closedTermInner]
  simp_rw [heq]
  rw [integral_multilinear_rowFilter lab (fun m => TC.hiddenRows (hiddenMatOf θ.1 m)) T]
  simp only [validClosedRowTuples, T, MultilinearMap.sum_apply,
    LinearMap.compMultilinearMap_apply, closedChainML_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun rows _ => ?_
  refine congrArg (closedIntegrandLin P S pA ηA pB ηB r baseCfg θ) ?_
  rw [show lab (Fin.last w.length) = .Y from Fin.snoc_last _ _]
  refine congrArg (auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ.1 .Y))
    (rows (Fin.last w.length))) * ·) ?_
  refine congrArg (wordChainOp P k κ w s) (funext fun q => ?_)
  have hlabq : lab q.castSucc = w[q].inMat := Fin.snoc_castSucc _ _ q
  change defectRow (TC.hiddenRows (hiddenMatOf θ.1 (lab q.castSucc))) (rows q.castSucc) =
    defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc)
  rw [hlabq]

private theorem envSlotOp_liftTagOp_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (s : Fin P.L) (t' t : TagLab k) (e' e : LowEnv P k κ) :
    envSlotOp P s (liftTagOp κ (Matrix.single t' t 1)) e' e =
      if (∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
          e' s = some (slotLab P s (t'.toLab1 κ)) ∧
          e s = some (slotLab P s (t.toLab1 κ)) then 1 else 0 := by
  simp only [envSlotOp, Matrix.of_apply]
  by_cases hoff : ∀ s' : Fin P.L, s' ≠ s → e' s' = e s'
  · have hL : ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
        e' s = some (slotLab P s (t'.toLab1 κ)) ∧
        e s = some (slotLab P s (t.toLab1 κ))) ↔
      (e' s = some (slotLab P s (t'.toLab1 κ)) ∧
        e s = some (slotLab P s (t.toLab1 κ))) := ⟨And.right, fun h => ⟨hoff, h⟩⟩
    rw [if_congr hL rfl rfl, if_pos hoff]
    cases hs : P.pattern s <;> cases h1 : e' s with
    | none => simp [slotLab, hs]
    | some x =>
      cases x <;> cases h2 : e s with
      | none => simp [slotLab, hs]
      | some y =>
        cases y <;> simp only [slotLab, hs, liftTagOp, Matrix.of_apply,
          Matrix.single_apply, reduceCtorEq, Option.some.injEq, Sum.inl.injEq,
          Sum.inr.injEq, and_false, false_and, ↓reduceIte]
        all_goals first
          | rfl
          | (rename_i l' l; cases l' <;> cases l <;> cases t' <;> cases t <;>
              simp [TagLab.ofLab1?, TagLab.toLab1, TagLab.tagP.injEq, TagLab.tagC.injEq, eq_comm])
  · have hL : ¬ ((∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
        e' s = some (slotLab P s (t'.toLab1 κ)) ∧
        e s = some (slotLab P s (t.toLab1 κ))) := fun h => hoff h.1
    rw [if_neg hL, if_neg hoff]

private theorem auxBlock_stepOp_mul_auxFilter {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (c : Change) (s : Fin P.L) (hr : κ)
    (u v p₁ p₂ : TC.Dat k) :
    auxBlock (stepOp P k κ c s *
      auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf t c.inMat)) hr)) (u, v) (p₁, p₂) =
    ((2 ^ k : ℂ)⁻¹) • ∑ mid : TC.Dat k,
      evalHidden t (rowFactorPoly c.inMat hr p₂ mid) •
        envSlotOp P s (liftTagOp κ (stepTagMat c p₁ mid u v)) := by
  ext e' e
  simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, auxFilter, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, defectRow_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, evalHidden_rowFactorPoly]
  have hhr : ∀ (r' : κ) (j : TC.Dat k),
      TC.hiddenRows (hiddenMatOf t c.inMat) r' j =
        (hiddenMatOf t c.inMat : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r') (.inl j) :=
    fun _ _ => rfl
  simp_rw [hhr]
  have hmid :
      (∑ x : AuxEnv P k κ,
        stepOp P k κ c s ((u, v), e') x *
          ((if x.1.1 = p₁ then 1 else 0) *
            (star ((hiddenMatOf t c.inMat : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr hr) (.inl p₂)) *
              (hiddenMatOf t c.inMat : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr hr) (.inl x.1.2)) *
            if x.2 = e then 1 else 0)) =
      ∑ mid : TC.Dat k,
        stepOp P k κ c s ((u, v), e') ((p₁, mid), e) *
          (star ((hiddenMatOf t c.inMat : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr hr) (.inl p₂)) *
            (hiddenMatOf t c.inMat : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr hr) (.inl mid)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single p₁]
    · refine Finset.sum_congr rfl fun mid _ => ?_
      rw [Finset.sum_eq_single e]
      · simp
      · intro e'' _ he''; simp [he'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun mid _ => Finset.sum_eq_zero fun e'' _ => by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mid _ => ?_
  have hstep : stepOp P k κ c s ((u, v), e') ((p₁, mid), e) =
      (2 ^ k : ℂ)⁻¹ * envSlotOp P s (liftTagOp κ (stepTagMat c p₁ mid u v)) e' e := by
    have hstar : star ((2 ^ k : ℂ)⁻¹) = (2 ^ k : ℂ)⁻¹ := by simp
    cases c with
    | fwdA =>
      rw [stepTagMat, fwdTagMat, envSlotOp_liftTagOp_eq]
      simp only [stepOp, stepOpFwdA, Matrix.of_apply, TagLab.toLab1, mul_ite, mul_one, mul_zero]
    | fwdB =>
      rw [stepTagMat, fwdTagMat, envSlotOp_liftTagOp_eq]
      simp only [stepOp, stepOpFwdB, Matrix.of_apply, TagLab.toLab1, mul_ite, mul_one, mul_zero]
    | revA =>
      rw [stepTagMat, revTagMat, envSlotOp_liftTagOp_eq]
      simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdA, Matrix.of_apply,
        TagLab.toLab1, apply_ite star, hstar, star_zero, mul_ite, mul_one, mul_zero]
      by_cases h : (∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
          e' s = some (slotLab P s (.tagC p₁ u)) ∧ e s = some (slotLab P s (.tagP v mid))
      · rw [if_pos ⟨fun s' hs' => (h.1 s' hs').symm, h.2.2, h.2.1⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨fun s' hs' => (h'.1 s' hs').symm, h'.2.2, h'.2.1⟩), if_neg h]
    | revB =>
      rw [stepTagMat, revTagMat, envSlotOp_liftTagOp_eq]
      simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdB, Matrix.of_apply,
        TagLab.toLab1, apply_ite star, hstar, star_zero, mul_ite, mul_one, mul_zero]
      by_cases h : (∀ s' : Fin P.L, s' ≠ s → e' s' = e s') ∧
          e' s = some (slotLab P s (.tagC mid u)) ∧ e s = some (slotLab P s (.tagP v p₁))
      · rw [if_pos ⟨fun s' hs' => (h.1 s' hs').symm, h.2.2, h.2.1⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨fun s' hs' => (h'.1 s' hs').symm, h'.2.2, h'.2.1⟩), if_neg h]
  rw [hstep]; ring

private theorem auxBlock_mul {k : ℕ} {E : Type*} [Fintype E]
    (W₁ W₂ : CMatrix (Aux k × E)) (q p : Aux k) :
    auxBlock (W₁ * W₂) q p = ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      auxBlock W₁ q (u, v) * auxBlock W₂ (u, v) p := by
  ext e' e
  simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

private theorem auxBlock_stepOp_commute_envSlotOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : Change) {s s' : Fin P.L} (hne : s' ≠ s) (Q : CMatrix (LC.Lab1 k κ))
    (q p : Aux k) :
    Commute (auxBlock (stepOp P k κ c s') q p) (envSlotOp P s Q) := by
  change auxBlock (stepOp P k κ c s') q p * envSlotOp P s Q =
    envSlotOp P s Q * auxBlock (stepOp P k κ c s') q p
  ext e' e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hstep : ∀ e₁ e₂ : LowEnv P k κ,
      stepOp P k κ c s' (q, e₁) (p, e₂) ≠ 0 →
        (∀ r, r ≠ s' → e₁ r = e₂ r) ∧ e₁ s = e₂ s := by
    intro e₁ e₂ h0
    have hspec : ∀ {c₀ : Change} {a₁ a₂ : Aux k} {x₁ x₂ : LowEnv P k κ},
        stepOp P k κ c₀ s' (a₁, x₁) (a₂, x₂) ≠ 0 → ∀ r, r ≠ s' → x₁ r = x₂ r := by
      intro c₀ a₁ a₂ x₁ x₂ h r hr
      cases c₀ <;> simp only [stepOp, stepOpFwdA, stepOpFwdB, Matrix.conjTranspose_apply,
        Matrix.of_apply, ne_eq, star_eq_zero, ite_eq_right_iff, Classical.not_imp] at h
      · exact h.1.1 r hr
      · exact (h.1.1 r hr).symm
      · exact h.1.1 r hr
      · exact (h.1.1 r hr).symm
    have hall := hspec h0
    exact ⟨hall, hall s hne.symm⟩
  let m1 : LowEnv P k κ := Function.update e' s' (e s')
  let m2 : LowEnv P k κ := Function.update e' s (e s)
  rw [Finset.sum_eq_single m1, Finset.sum_eq_single m2]
  · change stepOp P k κ c s' (q, e') (p, m1) *
        (if ∀ r : Fin P.L, r ≠ s → m1 r = e r then slotEntry (P.pattern s) Q (m1 s) (e s) else 0) =
      (if ∀ r : Fin P.L, r ≠ s → e' r = m2 r then slotEntry (P.pattern s) Q (e' s) (m2 s) else 0) *
        stepOp P k κ c s' (q, m2) (p, e)
    by_cases hoff : ∀ r : Fin P.L, r ≠ s → r ≠ s' → e' r = e r
    · have hm1s : m1 s = e' s := Function.update_of_ne hne.symm _ _
      have hm2s : m2 s = e s := Function.update_self s (e s) e'
      have hcond1 : ∀ r, r ≠ s → m1 r = e r := fun r hr => by
        by_cases hrs' : r = s'
        · subst hrs'; simp [m1]
        · rw [show m1 r = e' r from Function.update_of_ne hrs' _ _, hoff r hr hrs']
      have hcond2 : ∀ r, r ≠ s → e' r = m2 r := fun r hr => (Function.update_of_ne hr _ _).symm
      have hstep_eq : stepOp P k κ c s' (q, e') (p, m1) = stepOp P k κ c s' (q, m2) (p, e) := by
        have hm2_eq : m2 = Function.update e s' (e' s') := by
          funext r
          by_cases hrs : r = s
          · subst hrs; simp [m2, Function.update_of_ne hne.symm]
          · by_cases hr' : r = s'
            · subst hr'; simp [m2, Function.update_of_ne hne]
            · simp [m2, Function.update_of_ne hrs, Function.update_of_ne hr', hoff r hrs hr']
        have hcond_s : ∀ r, r ≠ s' → ((e' r = m1 r) ↔ (m2 r = e r)) := by
          intro r hr
          change (e' r = Function.update e' s' (e s') r) ↔ (m2 r = e r)
          rw [Function.update_of_ne hr, hm2_eq, Function.update_of_ne hr]
          by_cases hrs : r = s
          · subst hrs; simp [m2]
          · simp [hoff r hrs hr]
        have hms1 : m1 s' = e s' := Function.update_self s' (e s') e'
        have hms2 : m2 s' = e' s' := by rw [hm2_eq]; exact Function.update_self s' (e' s') e
        have hiff : ∀ P' : Prop, ((∀ r : Fin P.L, r ≠ s' → e' r = m1 r) ∧ P') ↔
            ((∀ r : Fin P.L, r ≠ s' → m2 r = e r) ∧ P') := fun P' =>
          and_congr_left fun _ => forall_congr' fun r => imp_congr_right fun hr => hcond_s r hr
        have hiff_sym : ∀ P' : Prop, ((∀ r : Fin P.L, r ≠ s' → m1 r = e' r) ∧ P') ↔
            ((∀ r : Fin P.L, r ≠ s' → e r = m2 r) ∧ P') := fun P' =>
          and_congr_left fun _ => forall_congr' fun r => imp_congr_right fun hr => by
            rw [eq_comm (a := m1 r), hcond_s r hr, eq_comm]
        cases c with
        | fwdA =>
          simp only [stepOp, stepOpFwdA, Matrix.of_apply, hms1, hms2]
          exact if_congr (hiff _) rfl rfl
        | fwdB =>
          simp only [stepOp, stepOpFwdB, Matrix.of_apply, hms1, hms2]
          exact if_congr (hiff _) rfl rfl
        | revA =>
          simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdA, Matrix.of_apply, hms1, hms2]
          congr 1; exact if_congr (hiff_sym _) rfl rfl
        | revB =>
          simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdB, Matrix.of_apply, hms1, hms2]
          congr 1; exact if_congr (hiff_sym _) rfl rfl
      rw [if_pos hcond1, if_pos hcond2, hm1s, hm2s, hstep_eq, mul_comm]
    · push Not at hoff
      obtain ⟨r, hrs, hrs', hrne⟩ := hoff
      have h1 : ¬ ∀ r', r' ≠ s → m1 r' = e r' := fun h =>
        hrne (by have hr := h r hrs; rwa [show m1 r = e' r from Function.update_of_ne hrs' _ _] at hr)
      have h2 : stepOp P k κ c s' (q, m2) (p, e) = 0 := by
        by_contra h0
        have hr := (hstep m2 e h0).1 r hrs'
        exact hrne (by rwa [show m2 r = e' r from Function.update_of_ne hrs _ _] at hr)
      rw [if_neg h1, h2, mul_zero, mul_zero]
  · intro x _ hx
    by_cases hs0 : stepOp P k κ c s' (q, x) (p, e) = 0
    · simp [auxBlock, hs0]
    · by_cases he0 : envSlotOp P s Q e' x = 0
      · simp [he0]
      · exfalso; apply hx
        have h1 := hstep x e hs0
        simp only [envSlotOp, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at he0
        funext r
        by_cases hr : r = s
        · subst hr; simp [m2, h1.2]
        · simp [m2, Function.update_of_ne hr, (he0.1 r hr).symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    by_cases hs0 : stepOp P k κ c s' (q, e') (p, x) = 0
    · simp [auxBlock, hs0]
    · by_cases he0 : envSlotOp P s Q x e = 0
      · simp [he0]
      · exfalso; apply hx
        have h1 := hstep e' x hs0
        simp only [envSlotOp, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at he0
        funext r
        by_cases hr' : r = s'
        · subst hr'; simp [m1, he0.1 r hne]
        · simp [m1, Function.update_of_ne hr', (h1.1 r hr').symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private def stepsChainOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (steps : List (Change × Fin P.L × κ)) :
    CMatrix (AuxEnv P k κ) :=
  listProdRev (steps.map fun x =>
    stepOp P k κ x.1 x.2.1 *
      auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf t x.1.inMat)) x.2.2))

private def stepsScale {L : ℕ} {κ : Type} (ηA ηB : ℝ) (k : ℕ) : List (Change × Fin L × κ) → ℂ
  | [] => 1
  | x :: rest =>
    ((changeScale (if x.1.box then ηB else ηA) * (2 ^ k : ℝ) : ℝ) : ℂ) * stepsScale ηA ηB k rest

private theorem stepsScale_stepsList {L : ℕ} {κ : Type} (ηA ηB : ℝ) (k : ℕ) (w : List Change)
    (s : Fin w.length → Fin L) (rows : Fin w.length → κ) :
    stepsScale ηA ηB k (stepsList w s rows) = (changeFactor ηA ηB k w : ℂ) := by
  have hgen : ∀ (steps : List (Change × Fin L × κ)),
      stepsScale ηA ηB k steps = (changeFactor ηA ηB k (steps.map Prod.fst) : ℂ) := by
    intro steps
    induction steps with
    | nil => simp [stepsScale]
    | cons x rest ih =>
      simp only [stepsScale, ih, List.map_cons]
      have hcf : changeFactor ηA ηB k (x.1 :: rest.map Prod.fst) =
          changeScale (if x.1.box then ηB else ηA) * (2 ^ k : ℝ) *
            changeFactor ηA ηB k (rest.map Prod.fst) := by
        cases hc : x.1 <;> simp [changeFactor, boxCount, Change.box, pow_succ] <;> ring
      rw [hcf, Complex.ofReal_mul]; push_cast; rfl
  rw [hgen]
  congr 2
  rw [stepsList, List.map_ofFn]
  apply List.ext_getElem <;> simp

private theorem auxBlock_stepsChainOp_commute_envSlotOp {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (steps : List (Change × Fin P.L × κ))
    {s : Fin P.L} (hs : s ∉ steps.map fun x => x.2.1) (Q : CMatrix (LC.Lab1 k κ))
    (q p : Aux k) :
    Commute (auxBlock (stepsChainOp P κ t steps) q p) (envSlotOp P s Q) := by
  induction steps generalizing q p with
  | nil =>
    change auxBlock 1 q p * envSlotOp P s Q = envSlotOp P s Q * auxBlock 1 q p
    have : auxBlock (1 : CMatrix (AuxEnv P k κ)) q p = if q = p then 1 else 0 := by
      ext e' e
      simp only [auxBlock, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hqp : q = p
      · subst hqp; simp [Matrix.one_apply]
      · simp [hqp]
    rw [this]; split_ifs <;> simp
  | cons x rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hs
    change auxBlock (stepsChainOp P κ t rest *
        (stepOp P k κ x.1 x.2.1 * auxFilter P k κ _)) q p * envSlotOp P s Q =
      envSlotOp P s Q * auxBlock (stepsChainOp P κ t rest *
        (stepOp P k κ x.1 x.2.1 * auxFilter P k κ _)) q p
    rw [auxBlock_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc1 := ih hs.2 q (u, v)
    have hc2 : Commute (auxBlock (stepOp P k κ x.1 x.2.1 *
        auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf t x.1.inMat)) x.2.2))
        (u, v) p) (envSlotOp P s Q) := by
      rw [auxBlock_stepOp_mul_auxFilter]
      have hsub : ∀ mid : TC.Dat k,
          Commute (envSlotOp P x.2.1 (liftTagOp κ (stepTagMat x.1 p.1 mid u v)))
            (envSlotOp P s Q) := by
        intro mid
        change envSlotOp P x.2.1 _ * envSlotOp P s Q = envSlotOp P s Q * envSlotOp P x.2.1 _
        ext e' e
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hne : x.2.1 ≠ s := Ne.symm hs.1
        let m1 : LowEnv P k κ := Function.update e' x.2.1 (e x.2.1)
        let m2 : LowEnv P k κ := Function.update e' s (e s)
        rw [Finset.sum_eq_single m1, Finset.sum_eq_single m2]
        · change (if ∀ r, r ≠ x.2.1 → e' r = m1 r then
              slotEntry (P.pattern x.2.1) _ (e' x.2.1) (m1 x.2.1) else 0) *
            (if ∀ r, r ≠ s → m1 r = e r then
              slotEntry (P.pattern s) Q (m1 s) (e s) else 0) =
            (if ∀ r, r ≠ s → e' r = m2 r then
              slotEntry (P.pattern s) Q (e' s) (m2 s) else 0) *
            (if ∀ r, r ≠ x.2.1 → m2 r = e r then
              slotEntry (P.pattern x.2.1) _ (m2 x.2.1) (e x.2.1) else 0)
          simp only [m1, m2, Function.update_self,
            Function.update_of_ne hne, Function.update_of_ne hne.symm]
          by_cases hoff : ∀ r : Fin P.L, r ≠ x.2.1 → r ≠ s → e' r = e r
          · have hc1 : ∀ r, r ≠ x.2.1 → e' r = Function.update e' x.2.1 (e x.2.1) r :=
              fun r hr => (Function.update_of_ne hr _ _).symm
            have hc2 : ∀ r, r ≠ s → Function.update e' x.2.1 (e x.2.1) r = e r := fun r hr => by
              by_cases hr' : r = x.2.1
              · subst hr'; simp
              · rw [Function.update_of_ne hr']; exact hoff r hr' hr
            have hc3 : ∀ r, r ≠ s → e' r = Function.update e' s (e s) r :=
              fun r hr => (Function.update_of_ne hr _ _).symm
            have hc4 : ∀ r, r ≠ x.2.1 → Function.update e' s (e s) r = e r := fun r hr => by
              by_cases hr' : r = s
              · subst hr'; simp
              · rw [Function.update_of_ne hr']; exact hoff r hr hr'
            rw [if_pos hc1, if_pos hc2, if_pos hc3, if_pos hc4, mul_comm]
          · push Not at hoff
            obtain ⟨r, hr1, hr2, hrne⟩ := hoff
            have h1 : ¬ ∀ r', r' ≠ s → Function.update e' x.2.1 (e x.2.1) r' = e r' := fun h =>
              hrne (by simpa [Function.update_of_ne hr1] using h r hr2)
            have h2 : ¬ ∀ r', r' ≠ x.2.1 → Function.update e' s (e s) r' = e r' := fun h =>
              hrne (by simpa [Function.update_of_ne hr2] using h r hr1)
            rw [if_neg h1, if_neg h2, mul_zero, mul_zero]
        · intro y _ hy
          simp only [envSlotOp, Matrix.of_apply]
          split_ifs with h1 h2
          · exfalso; apply hy; funext r
            by_cases hr : r = s
            · subst hr; simp [m2, h2 r hne.symm]
            · simp [m2, Function.update_of_ne hr, (h1 r hr).symm]
          · simp
          · simp
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          simp only [envSlotOp, Matrix.of_apply]
          split_ifs with h1 h2
          · exfalso; apply hy; funext r
            by_cases hr : r = x.2.1
            · subst hr; simp [m1, h2 x.2.1 hne]
            · simp [m1, Function.update_of_ne hr, (h1 r hr).symm]
          · simp
          · simp
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Commute.smul_left (Commute.sum_left _ _ _ fun mid _ =>
        Commute.smul_left (hsub mid) _) _
    exact (hc1.mul_left hc2).eq

private theorem eval_openAccPoly_eq_inner {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (a i g j : TC.Dat k)
    (steps : List (Change × Fin P.L × κ))
    (Q_L : Fin P.L → CMatrix (LC.Lab1 k κ))
    (cfg : Fin P.L → SlotInsert k)
    (hQ_L : ∀ r', Q_L r' = 1 ∨ Q_L r' = LC.activeProj ∨ Q_L r' = LC.idleProj)
    (hCfg : ∀ r', (cfg r').isOpen = true → Q_L r' = (cfg r').toLabOp κ ∧ (Q_L r' = 1 ∨ Q_L r' = LC.activeProj))
    (hCfgClosed : ∀ r', (cfg r').isOpen = false → Q_L r' * (cfg r').toLabOp κ = (cfg r').toLabOp κ)
    (hOpen : ∀ x ∈ steps, (cfg x.2.1).isOpen = true)
    (hNodup : (steps.map fun x => x.2.1).Nodup)
    (p₁ p₂ q₁ q₂ : TC.Dat k) :
    stepsScale ηA ηB k steps *
      (star (ψ P S pA ηA pB ηB r false (t, UV)) ⬝ᵥ
        (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          liftEnv P k κ (envMaskOp P Q_L *
            auxBlock (stepsChainOp P κ t steps) (q₁, q₂) (p₁, p₂) *
            envMaskOp P fun r' => (cfg r').toLabOp κ)) *ᵥ
         ψ P S pA ηA pB ηB r true (t, UV))) =
    evalHidden t (openAccPoly P S pA ηA pB ηB r UV a i g j steps cfg p₁ p₂ q₁ q₂) := by
  induction steps generalizing cfg p₁ p₂ with
  | nil =>
    have hblk : auxBlock (stepsChainOp P κ t []) (q₁, q₂) (p₁, p₂) =
        if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0 := by
      ext e' e
      simp only [stepsChainOp, List.map_nil, listProdRev_nil, auxBlock, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases h : p₁ = q₁ ∧ p₂ = q₂
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.one_apply]
      · have : ¬ (q₁ = p₁ ∧ q₂ = p₂) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp [h, this]
    rw [stepsScale, one_mul, hblk]
    by_cases h : p₁ = q₁ ∧ p₂ = q₂
    · rw [if_pos h, Matrix.mul_one, envMaskOp_mul]
      have hmask : (fun r' => Q_L r' * (cfg r').toLabOp κ) = fun r' => (cfg r').toLabOp κ := by
        funext r'
        cases ho : (cfg r').isOpen
        · exact hCfgClosed r' ho
        · rw [← (hCfg r' ho).1]; exact labOp_mul_self_of_valid (hQ_L r')
      rw [hmask, liftEnv_envMaskOp, ← crossWith_eq_inner, openAccPoly, if_pos h,
        eval_crossPoly P S hηA hηB]
    · simp [h, openAccPoly, liftEnv_zero]
  | cons x rest ih =>
    rcases x with ⟨c, s, hr⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hs_not_mem, hrest_nodup⟩
    have hs_open : (cfg s).isOpen = true := hOpen (c, s, hr) (by simp)
    have hrest_open : ∀ y ∈ rest, (cfg y.2.1).isOpen = true := fun y hy => hOpen y (by simp [hy])
    change _ * _ = _
    have hmul : stepsChainOp P κ t ((c, s, hr) :: rest) =
        stepsChainOp P κ t rest *
          (stepOp P k κ c s *
            auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf t c.inMat)) hr)) := rfl
    have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
    have hcancel : ((changeScale (if c.box then ηB else ηA) * (2 ^ k : ℝ) : ℝ) : ℂ) *
        (2 ^ k : ℂ)⁻¹ = (changeScale (if c.box then ηB else ηA) : ℂ) := by
      push_cast; rw [mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
    rw [hmul, auxBlock_mul]
    simp only [auxBlock_stepOp_mul_auxFilter, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, liftEnv_smul, liftEnv_sum,
      Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    rw [stepsScale]
    simp_rw [Finset.mul_sum]
    conv_rhs =>
      rw [openAccPoly, evalHidden_sum]
      arg 2; ext mid
      rw [evalHidden_sum]
      arg 2; ext u
      rw [evalHidden_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun mid _ => ?_
    have hcomm := (auxBlock_stepsChainOp_commute_envSlotOp P t rest hs_not_mem
      (liftTagOp κ (stepTagMat c p₁ mid u v)) (q₁, q₂) (u, v)).eq
    have hQs_open := hCfg s hs_open
    have hmat_eq :
        envMaskOp P Q_L *
          (auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) *
            envSlotOp P s (liftTagOp κ (stepTagMat c p₁ mid u v))) *
          envMaskOp P (fun r' => (cfg r').toLabOp κ) =
        envMaskOp P Q_L *
          auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) *
          envMaskOp P (fun r' =>
            (Function.update cfg s (.tagged (stepTagMat c p₁ mid u v)) r').toLabOp κ) := by
      calc envMaskOp P Q_L *
              (auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) *
                envSlotOp P s (liftTagOp κ (stepTagMat c p₁ mid u v))) *
              envMaskOp P (fun r' => (cfg r').toLabOp κ)
          = envMaskOp P Q_L * auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) *
              (envSlotOp P s (liftTagOp κ (stepTagMat c p₁ mid u v)) *
                envMaskOp P (fun r' => (cfg r').toLabOp κ)) := by
            simp only [Matrix.mul_assoc]
        _ = envMaskOp P Q_L * auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) *
              envMaskOp P (Function.update (fun r' => (cfg r').toLabOp κ) s
                (liftTagOp κ (stepTagMat c p₁ mid u v) * (cfg s).toLabOp κ)) := by
            rw [envSlotOp_mul_envMaskOp]
        _ = _ := by
            refine congrArg (fun M => envMaskOp P Q_L *
                auxBlock (stepsChainOp P κ t rest) (q₁, q₂) (u, v) * M)
              (congrArg (envMaskOp P) (funext fun r' => ?_))
            by_cases hr' : r' = s
            · subst hr'
              simp only [Function.update_self]
              rw [show (cfg r').toLabOp κ = Q_L r' from hQs_open.1.symm]
              exact liftTagOp_mul_labOp hQs_open.2 _
            · simp [Function.update_of_ne hr']
    rw [hmat_eq]
    have hih := ih (Function.update cfg s (.tagged (stepTagMat c p₁ mid u v)))
      (fun r' hr' => by
        by_cases heq : r' = s
        · subst heq; simp [SlotInsert.isOpen] at hr'
        · rw [Function.update_of_ne heq] at hr' ⊢; exact hCfg r' hr')
      (fun r' hr' => by
        by_cases heq : r' = s
        · subst heq
          simp only [Function.update_self, SlotInsert.toLabOp]
          exact labOp_mul_liftTagOp hQs_open.2 _
        · rw [Function.update_of_ne heq] at hr' ⊢; exact hCfgClosed r' hr')
      (fun y hy => by
        have hne : y.2.1 ≠ s := fun e => hs_not_mem (e ▸ List.mem_map_of_mem (f := fun z => z.2.1) hy)
        rw [Function.update_of_ne hne]; exact hrest_open y hy)
      hrest_nodup u v
    rw [evalHidden_mul, evalHidden_mul, evalHidden_C, ← hih, ← hcancel]
    ring

private theorem stepsChainOp_stepsList {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (κ : Type) [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (w : List Change)
    (s : Fin w.length → Fin P.L) (rows : Fin w.length → κ) :
    stepsChainOp P κ t (stepsList w s rows) =
      wordChainOp P k κ w s fun q =>
        defectRow (TC.hiddenRows (hiddenMatOf t w[q].inMat)) (rows q) := by
  simp only [stepsChainOp, stepsList, wordChainOp, List.map_ofFn, Function.comp_def]

private theorem avoidsRow_sum {k : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq κ]
    (m : HiddenMat) (hr : κ) (s : Finset ι) (f : ι → MvPolynomial (HiddenVar k κ) ℂ)
    (hf : ∀ x ∈ s, (chartOf k κ m).AvoidsRow (Sum.inr hr) (f x)) :
    (chartOf k κ m).AvoidsRow (Sum.inr hr) (∑ x ∈ s, f x) := fun y => by
  rw [map_sum]; exact Finset.sum_eq_zero fun x hx => hf x hx y

private theorem rowOnlyLeading_sum {k : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq κ]
    (m : HiddenMat) (a₀ : TC.Dat k) (s : Finset ι) (f : ι → MvPolynomial (HiddenVar k κ) ℂ)
    (hf : ∀ x ∈ s, (chartOf k κ m).RowOnlyLeading a₀ (f x)) :
    (chartOf k κ m).RowOnlyLeading a₀ (∑ x ∈ s, f x) := fun y => by
  rw [map_sum]; exact Finset.sum_eq_zero fun x hx => hf x hx y

private theorem openAccPoly_avoidsRow {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (a i g j : TC.Dat k)
    (steps : List (Change × Fin P.L × κ)) (cfg : Fin P.L → SlotInsert k)
    (p₁ p₂ q₁ q₂ : TC.Dat k) (m : HiddenMat) (hr : κ)
    (havoid : ∀ x ∈ steps, (x.1.inMat, x.2.2) ≠ (m, hr)) :
    (chartOf k κ m).AvoidsRow (Sum.inr hr)
      (openAccPoly P S pA ηA pB ηB r UV a i g j steps cfg p₁ p₂ q₁ q₂) := by
  induction steps generalizing cfg p₁ p₂ with
  | nil =>
    simp only [openAccPoly]
    split_ifs
    · exact crossPoly_avoidsRow P S pA ηA pB ηB r UV cfg (a, i) (g, j) m hr
    · exact (chartOf k κ m).avoidsRow_of_vars fun v hv => by simp at hv
  | cons x rest ih =>
    rcases x with ⟨c, s, hx⟩
    simp only [openAccPoly]
    have hne : m ≠ c.inMat ∨ hr ≠ hx := by
      have := havoid (c, s, hx) (by simp)
      by_contra h; push Not at h; exact this (Prod.ext h.1.symm h.2.symm)
    refine avoidsRow_sum m hr _ _ fun mid _ => avoidsRow_sum m hr _ _ fun u _ =>
      avoidsRow_sum m hr _ _ fun v _ => HaarChart.AvoidsRow.mul ?_ ?_
    · exact HaarChart.AvoidsRow.mul
        ((chartOf k κ m).avoidsRow_of_vars fun y hy => by simp at hy)
        (rowFactorPoly_avoidsRow hne p₂ mid)
    · exact ih _ u v fun y hy => havoid y (by simp [hy])

private theorem openAccPoly_rowOnlyLeading {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (a i g j : TC.Dat k)
    (steps : List (Change × Fin P.L × κ)) (cfg : Fin P.L → SlotInsert k)
    (p₁ p₂ q₁ q₂ : TC.Dat k) (m : HiddenMat) (a₀ : TC.Dat k) :
    (chartOf k κ m).RowOnlyLeading a₀
      (openAccPoly P S pA ηA pB ηB r UV a i g j steps cfg p₁ p₂ q₁ q₂) := by
  induction steps generalizing cfg p₁ p₂ with
  | nil =>
    simp only [openAccPoly]
    split_ifs
    · exact crossPoly_rowOnlyLeading P S pA ηA pB ηB r UV cfg (a, i) (g, j) m a₀
    · exact (chartOf k κ m).rowOnlyLeading_of_vars fun v hv => by simp at hv
  | cons x rest ih =>
    rcases x with ⟨c, s, hx⟩
    simp only [openAccPoly]
    refine rowOnlyLeading_sum m a₀ _ _ fun mid _ => rowOnlyLeading_sum m a₀ _ _ fun u _ =>
      rowOnlyLeading_sum m a₀ _ _ fun v _ => HaarChart.RowOnlyLeading.mul ?_ ?_
    · exact HaarChart.RowOnlyLeading.mul
        ((chartOf k κ m).rowOnlyLeading_of_vars fun y hy => by simp at hy)
        (rowFactorPoly_rowOnlyLeading c.inMat m hx p₂ mid a₀)
    · exact ih _ u v

private theorem openAccPoly_concat {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (a i g j : TC.Dat k)
    (steps : List (Change × Fin P.L × κ)) (cfg : Fin P.L → SlotInsert k)
    (c : Change) (s_new : Fin P.L) (hr : κ)
    (hnot : s_new ∉ steps.map fun x => x.2.1)
    (p₁ p₂ u v : TC.Dat k) :
    openAccPoly P S pA ηA pB ηB r UV a i g j (steps ++ [(c, s_new, hr)]) cfg p₁ p₂ u v =
      ∑ q₁ : TC.Dat k, ∑ q₂ : TC.Dat k, ∑ mid : TC.Dat k,
        MvPolynomial.C (changeScale (if c.box then ηB else ηA) : ℂ) *
          rowFactorPoly c.inMat hr q₂ mid *
          openAccPoly P S pA ηA pB ηB r UV a i g j steps
            (Function.update cfg s_new (.tagged (stepTagMat c q₁ mid u v))) p₁ p₂ q₁ q₂ := by
  induction steps generalizing cfg p₁ p₂ with
  | nil =>
    simp only [List.nil_append, openAccPoly]
    symm
    rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single p₂]
      · refine Finset.sum_congr rfl fun mid _ => ?_
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp only [and_self, ↓reduceIte]
          · intro v' _ hv'; simp [hv']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hu'; exact Finset.sum_eq_zero fun v' _ => by simp [hu']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q₂ _ hq₂; exact Finset.sum_eq_zero fun mid _ => by simp [Ne.symm hq₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun q₂ _ =>
        Finset.sum_eq_zero fun mid _ => by simp [Ne.symm hq₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  | cons x rest ih =>
    rcases x with ⟨c₀, s₀, hr₀⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rcases hnot with ⟨hne, hrest⟩
    simp only [List.cons_append, openAccPoly]
    simp_rw [ih _ hrest, Finset.mul_sum]
    -- reorder sums and swap Function.update
    trans ∑ q₁, ∑ q₂, ∑ mid, ∑ m₀, ∑ u₀, ∑ v₀,
        MvPolynomial.C (changeScale (if c₀.box then ηB else ηA) : ℂ) *
          rowFactorPoly c₀.inMat hr₀ p₂ m₀ *
          (MvPolynomial.C (changeScale (if c.box then ηB else ηA) : ℂ) *
            rowFactorPoly c.inMat hr q₂ mid *
            openAccPoly P S pA ηA pB ηB r UV a i g j rest
              (Function.update (Function.update cfg s₀ (.tagged (stepTagMat c₀ p₁ m₀ u₀ v₀)))
                s_new (.tagged (stepTagMat c q₁ mid u v))) u₀ v₀ q₁ q₂)
    · -- pull q₁, q₂, mid outside
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext u₀
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext u₀; arg 2; ext q₁
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext u₀; arg 2; ext q₁; arg 2; ext q₂
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext q₁; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext q₁; arg 2; ext q₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
        Finset.sum_congr rfl fun mid _ => Finset.sum_congr rfl fun m₀ _ =>
          Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun v₀ _ => ?_
      rw [Function.update_comm hne]
      ring

private theorem pderiv_openAccPoly_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ} (hηA : ηA ≠ 1) (hηB : ηB ≠ 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) (a i g j : TC.Dat k)
    (steps : List (Change × Fin P.L × κ)) (cfg : Fin P.L → SlotInsert k)
    (p₁ p₂ q₁ q₂ mid : TC.Dat k) (m : HiddenMat) :
    MvPolynomial.pderiv (varEnt m (.inl q₁) (.inl mid))
        (openAccPoly P S pA ηA pB ηB r UV a i g j steps cfg p₁ p₂ q₁ q₂) =
      ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
        ∑ s_new ∈ Finset.univ.filter (fun s_new : Fin P.L =>
            s_new ∈ slotSet P c.box ∧ (cfg s_new).isOpen = true ∧
              s_new ∉ steps.map fun x => x.2.1),
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.C (changeScale (if c.box then ηB else ηA) : ℂ) *
              MvPolynomial.X (varCnj c.outMat (.inl u) (.inl v)) *
              openAccPoly P S pA ηA pB ηB r UV a i g j steps
                (Function.update cfg s_new (.tagged (stepTagMat c q₁ mid u v))) p₁ p₂ q₁ q₂ := by
  induction steps generalizing cfg p₁ p₂ with
  | nil =>
    simp only [openAccPoly, List.map_nil, List.not_mem_nil, not_false_eq_true, and_true]
    split_ifs with hpq
    · rcases hpq with ⟨hp1, hp2⟩
      subst hp1; subst hp2
      cases m with
      | X =>
        have hc : (Finset.univ.filter fun c : Change => c.inMat = .X) = {.fwdA} := by
          ext c; cases c <;> simp [Change.inMat]
        rw [hc, Finset.sum_singleton, pderiv_X_crossPoly P S pA hηA pB ηB r UV cfg p₁ mid (a, i) (g, j)]
        have hfs : (Finset.univ.filter fun s_new : Fin P.L =>
            s_new ∈ slotSet P Change.fwdA.box ∧ (cfg s_new).isOpen = true) =
            (slotsA P).filter fun s_new => (cfg s_new).isOpen = true := by
          ext s_new; simp [slotsA, Change.box]
        rw [hfs, Finset.sum_filter]
        rfl
      | Y =>
        have hc : (Finset.univ.filter fun c : Change => c.inMat = .Y) = {.fwdB} := by
          ext c; cases c <;> simp [Change.inMat]
        rw [hc, Finset.sum_singleton, pderiv_Y_crossPoly P S pA ηA pB hηB r UV cfg p₁ mid (a, i) (g, j)]
        have hfs : (Finset.univ.filter fun s_new : Fin P.L =>
            s_new ∈ slotSet P Change.fwdB.box ∧ (cfg s_new).isOpen = true) =
            (slotsB P).filter fun s_new => (cfg s_new).isOpen = true := by
          ext s_new; simp [slotsB, Change.box]
        rw [hfs, Finset.sum_filter]
        rfl
      | Z =>
        have hc : (Finset.univ.filter fun c : Change => c.inMat = .Z) = {.revA, .revB} := by
          ext c; cases c <;> simp [Change.inMat]
        rw [hc, Finset.sum_pair (by decide),
          pderiv_Z_crossPoly P S pA hηA pB hηB r UV cfg p₁ mid (a, i) (g, j)]
        congr 1
        · have hfs : (Finset.univ.filter fun s_new : Fin P.L =>
              s_new ∈ slotSet P Change.revA.box ∧ (cfg s_new).isOpen = true) =
              (slotsA P).filter fun s_new => (cfg s_new).isOpen = true := by
            ext s_new; simp [slotsA, Change.box]
          rw [hfs, Finset.sum_filter]
          rfl
        · have hfs : (Finset.univ.filter fun s_new : Fin P.L =>
              s_new ∈ slotSet P Change.revB.box ∧ (cfg s_new).isOpen = true) =
              (slotsB P).filter fun s_new => (cfg s_new).isOpen = true := by
            ext s_new; simp [slotsB, Change.box]
          rw [hfs, Finset.sum_filter]
          rfl
    · rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s _ =>
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      simp [hpq]
  | cons x rest ih =>
    rcases x with ⟨c₀, s₀, hr₀⟩
    simp only [openAccPoly, map_sum, List.map_cons, List.mem_cons, not_or]
    have hstep : ∀ m₀ u₀ v₀,
        MvPolynomial.pderiv (varEnt m (.inl q₁) (.inl mid))
          (MvPolynomial.C (changeScale (if c₀.box then ηB else ηA) : ℂ) *
            rowFactorPoly c₀.inMat hr₀ p₂ m₀ *
            openAccPoly P S pA ηA pB ηB r UV a i g j rest
              (Function.update cfg s₀ (.tagged (stepTagMat c₀ p₁ m₀ u₀ v₀))) u₀ v₀ q₁ q₂) =
        MvPolynomial.C (changeScale (if c₀.box then ηB else ηA) : ℂ) *
          rowFactorPoly c₀.inMat hr₀ p₂ m₀ *
          MvPolynomial.pderiv (varEnt m (.inl q₁) (.inl mid))
            (openAccPoly P S pA ηA pB ηB r UV a i g j rest
              (Function.update cfg s₀ (.tagged (stepTagMat c₀ p₁ m₀ u₀ v₀))) u₀ v₀ q₁ q₂) := by
      intro m₀ u₀ v₀
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        pderiv_visible_rowFactorPoly, zero_mul, mul_zero, add_zero, zero_mul, zero_add]
    simp_rw [hstep, ih]
    have hfilt : ∀ (c : Change) (M : CMatrix (TagLab k)),
        (Finset.univ.filter fun s_new : Fin P.L =>
            s_new ∈ slotSet P c.box ∧
              (Function.update cfg s₀ (.tagged M) s_new).isOpen = true ∧
              s_new ∉ rest.map fun y => y.2.1) =
        (Finset.univ.filter fun s_new : Fin P.L =>
            s_new ∈ slotSet P c.box ∧ (cfg s_new).isOpen = true ∧
              s_new ≠ s₀ ∧ s_new ∉ rest.map fun y => y.2.1) := by
      intro c M; ext s_new
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : s_new = s₀
      · subst h; simp [SlotInsert.isOpen]
      · simp [Function.update_of_ne h, h]
    simp_rw [hfilt, Finset.mul_sum]
    trans ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
        ∑ s_new ∈ Finset.univ.filter (fun s_new : Fin P.L =>
            s_new ∈ slotSet P c.box ∧ (cfg s_new).isOpen = true ∧
              s_new ≠ s₀ ∧ s_new ∉ rest.map fun y => y.2.1),
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            ∑ m₀ : TC.Dat k, ∑ u₀ : TC.Dat k, ∑ v₀ : TC.Dat k,
              MvPolynomial.C (changeScale (if c₀.box then ηB else ηA) : ℂ) *
                rowFactorPoly c₀.inMat hr₀ p₂ m₀ *
                (MvPolynomial.C (changeScale (if c.box then ηB else ηA) : ℂ) *
                  MvPolynomial.X (varCnj c.outMat (.inl u) (.inl v)) *
                  openAccPoly P S pA ηA pB ηB r UV a i g j rest
                    (Function.update (Function.update cfg s₀ (.tagged (stepTagMat c₀ p₁ m₀ u₀ v₀)))
                      s_new (.tagged (stepTagMat c q₁ mid u v))) u₀ v₀ q₁ q₂)
    · -- pull c, s_new, u, v outside m₀, u₀, v₀
      simp_rw [Finset.sum_comm (t := Finset.univ.filter fun c : Change => c.inMat = m)]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.sum_comm (t := Finset.univ.filter fun s_new : Fin P.L =>
          s_new ∈ slotSet P c.box ∧ (cfg s_new).isOpen = true ∧
            s_new ≠ s₀ ∧ s_new ∉ rest.map fun y => y.2.1)]
      refine Finset.sum_congr rfl fun s_new _ => ?_
      conv_lhs =>
        arg 2; ext m₀; arg 2; ext u₀
        rw [Finset.sum_comm]
        arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext m₀
        rw [Finset.sum_comm]
        arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s_new hs_new => ?_
      have hne : s₀ ≠ s_new := Ne.symm (Finset.mem_filter.mp hs_new).2.2.2.1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun u₀ _ =>
          Finset.sum_congr rfl fun v₀ _ => ?_
      rw [Function.update_comm hne]
      ring

private theorem sum_validSlotTuples_snoc {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) (c : Change)
    {M : Type*} [AddCommMonoid M]
    (F : (Fin (w ++ [c]).length → Fin P.L) → M) :
    ∑ s ∈ validSlotTuples P baseCfg (w ++ [c]), F s =
      ∑ s ∈ validSlotTuples P baseCfg w,
        ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
          F (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp))) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun s _ => (⟨fun q => s (q.castSucc.cast (by simp)),
      s ((Fin.last w.length).cast (by simp))⟩ : (_ : Fin w.length → Fin P.L) × Fin P.L))
    (fun p _ q => Fin.snoc (α := fun _ => Fin P.L) p.1 p.2 (q.cast (by simp))) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [validSlotTuples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ⊢
    rcases hs with ⟨hinj, hmem⟩
    refine ⟨⟨fun a b hab => Fin.castSucc_injective w.length (by
      have := hinj hab; exact Fin.ext (by simpa using congrArg Fin.val this)), fun q => ?_⟩, ?_, ?_⟩
    · have hlen : (w ++ [c]).length = w.length + 1 := by simp
      have := hmem (q.castSucc.cast hlen.symm)
      have heq : (w ++ [c])[q.castSucc.cast hlen.symm] = w[q] := by
        show (w ++ [c])[q.val]'(by simp) = w[q.val]'q.isLt
        exact List.getElem_append_left q.isLt
      rwa [heq] at this
    · have hlen : (w ++ [c]).length = w.length + 1 := by simp
      have := hmem ((Fin.last w.length).cast hlen.symm)
      have heq : (w ++ [c])[(Fin.last w.length).cast hlen.symm] = c := by
        show (w ++ [c])[w.length]'(by simp) = c
        exact (List.getElem_append_right (le_refl _)).trans (by simp)
      rwa [heq] at this
    · intro q h
      have hcast := congrArg Fin.val (hinj h)
      have := q.isLt
      simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last] at hcast
      omega
  · rintro ⟨s, s_new⟩ hp
    simp only [validSlotTuples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    rcases hp with ⟨⟨hinj, hmem⟩, hs_new, hne⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hlen : (w ++ [c]).length = w.length + 1 := by simp
      have hab' : Fin.snoc (α := fun _ => Fin P.L) s s_new (a.cast hlen) =
          Fin.snoc (α := fun _ => Fin P.L) s s_new (b.cast hlen) := hab
      have hfin : a.cast hlen = b.cast hlen := by
        generalize ha : a.cast hlen = a'
        generalize hb : b.cast hlen = b'
        rw [ha, hb] at hab'
        induction a' using Fin.lastCases with
        | last =>
          induction b' using Fin.lastCases with
          | last => rfl
          | cast b' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
            exact absurd hab'.symm (hne b')
        | cast a' =>
          induction b' using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
            exact absurd hab' (hne a')
          | cast b' =>
            simp only [Fin.snoc_castSucc] at hab'
            exact congrArg Fin.castSucc (hinj hab')
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · intro q
      have := q.isLt
      simp only [List.length_append, List.length_singleton] at this
      by_cases hlt : q.val < w.length
      · have heq : (w ++ [c])[q] = w[q.val]'hlt := List.getElem_append_left hlt
        rw [heq]
        have := hmem ⟨q.val, hlt⟩
        convert this using 1
        simp only [Fin.snoc, Fin.val_cast, dif_pos hlt, cast_eq]
        exact congrArg s (Fin.ext rfl)
      · have hlast : q.val = w.length := by omega
        have heq : (w ++ [c])[q] = c := by
          change (w ++ [c])[q.val]'q.isLt = c
          rw [List.getElem_append_right (by omega)]; simp [hlast]
        rw [heq]
        convert hs_new using 1
        simp only [Fin.snoc, Fin.val_cast, dif_neg (by omega), cast_eq]
  · intro s _; funext q
    by_cases hlt : q.val < w.length
    · simp only [Fin.snoc, Fin.val_cast, dif_pos hlt, cast_eq]
      exact congrArg s (Fin.ext rfl)
    · have hlast : q.val = w.length := by have := q.isLt; simp at this; omega
      simp only [Fin.snoc, Fin.val_cast, dif_neg (by omega), cast_eq]
      exact congrArg s (Fin.ext (by simp [hlast]))
  · rintro ⟨s, s_new⟩ _
    exact Sigma.ext (funext fun q => by
      simp only [Fin.snoc, Fin.val_cast, Fin.val_castSucc, q.isLt, ↓reduceDIte, cast_eq]
      exact congrArg s (Fin.ext rfl))
      (by simp [Fin.snoc])
  · intro s _; congr 1; funext q
    by_cases hlt : q.val < w.length
    · simp only [Fin.snoc, Fin.val_cast, dif_pos hlt, cast_eq]
      exact congrArg s (Fin.ext rfl)
    · have hlast : q.val = w.length := by have := q.isLt; simp at this; omega
      simp only [Fin.snoc, Fin.val_cast, dif_neg (by omega), cast_eq]
      exact congrArg s (Fin.ext (by simp [hlast]))

private theorem stepsList_snoc {L : ℕ} {κ : Type} (w : List Change)
    (s : Fin w.length → Fin L) (rows : Fin w.length → κ)
    (c : Change) (s_new : Fin L) (hr : κ) :
    stepsList (w ++ [c])
      (fun q => Fin.snoc (α := fun _ => Fin L) s s_new (q.cast (by simp)))
      (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))) =
    stepsList w s rows ++ [(c, s_new, hr)] := by
  apply List.ext_getElem
  · simp [stepsList]
  · intro idx h1 h2
    simp only [stepsList, List.getElem_ofFn]
    by_cases hlt : idx < w.length
    · have hw_lt : (w ++ [c])[idx]'(by simp; omega) = w[idx]'hlt :=
        List.getElem_append_left hlt
      have hs_lt : idx < (List.ofFn fun q : Fin w.length => (w[q], s q, rows q)).length := by
        simp [hlt]
      rw [List.getElem_append_left hs_lt]
      simp only [List.getElem_ofFn, Fin.getElem_fin]
      rw [hw_lt]
      exact Prod.ext rfl (Prod.ext (by simp [Fin.snoc, hlt]) (by simp [Fin.snoc, hlt]))
    · have heq : idx = w.length := by simp [stepsList] at h1; omega
      subst heq
      simp [List.getElem_append_right, Fin.snoc]

private theorem sum_validRowTuples_snoc {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : List Change) (c : Change) {M : Type*} [AddCommMonoid M]
    (F : (Fin (w ++ [c]).length → κ) → M) :
    ∑ rows ∈ validRowTuples κ (w ++ [c]), F rows =
      ∑ rows ∈ validRowTuples κ w,
        ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
            ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (c.inMat, hr)),
          F (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))) := by
  have hlen : (w ++ [c]).length = w.length + 1 := by simp
  let wfn : Fin (w.length + 1) → κ → HiddenMat × κ := fun q hr =>
    ((w ++ [c])[q.cast hlen.symm].inMat, hr)
  have hA : ∀ q : Fin w.length, (w ++ [c])[q.castSucc.cast hlen.symm] = w[q] :=
    fun q => List.getElem_append_left q.isLt
  have hB : (w ++ [c])[(Fin.last w.length).cast hlen.symm] = c :=
    (List.getElem_append_right (le_refl _)).trans (by simp)
  have heq_f : ∑ rows ∈ validRowTuples κ (w ++ [c]), F rows =
      ∑ rows ∈ Finset.univ.filter (fun rows : Fin (w.length + 1) → κ =>
        Function.Injective fun i : Fin (w.length + 1) => wfn i (rows i)),
        F (fun q => rows (q.cast hlen)) := by
    refine Finset.sum_bij'
      (fun r _ q => r (q.cast hlen.symm))
      (fun r _ q => r (q.cast hlen)) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [validRowTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val (hr hab))
    · intro r hr
      simp only [validRowTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro a b hab
      have hab' : wfn (a.cast hlen) (r (a.cast hlen)) = wfn (b.cast hlen) (r (b.cast hlen)) := by
        simpa only [wfn, Fin.cast_cast, Fin.cast_eq_self] using hab
      exact Fin.ext (by simpa using congrArg Fin.val (hr hab'))
    · intro r _; funext q; exact congrArg r (Fin.ext rfl)
    · intro r _; funext q; exact congrArg r (Fin.ext rfl)
    · intro r _; rfl
  rw [heq_f, sum_distinct_rows_snoc (J := w.length) (w := wfn)]
  have hwfn_init : (Finset.univ.filter fun rows : Fin w.length → κ =>
      Function.Injective fun i : Fin w.length => wfn i.castSucc (rows i)) =
      validRowTuples κ w := by
    ext rows; simp only [validRowTuples, Finset.mem_filter, Finset.mem_univ, true_and, wfn, hA]
  rw [hwfn_init]
  refine Finset.sum_congr rfl fun rows _ => ?_
  have h1 : (Finset.univ.filter fun x : κ =>
      ∀ i : Fin w.length, wfn i.castSucc (rows i) ≠ wfn (Fin.last w.length) x) =
      Finset.univ.filter fun hr : κ =>
        ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (c.inMat, hr) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, wfn, hA, hB]
  rw [h1]

private theorem auxBlock_shortest_pair {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : TC.HiddenTriple (TC.Dat k) κ) (s t' : Fin P.L) (a i g j : TC.Dat k) :
    auxBlock (auxFilter P k κ (TC.defect t.2.1) *
      (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
        (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1)))) (g, i) (a, j) =
    ((2 ^ k : ℂ)⁻¹) ^ 2 •
      ∑ l : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ i' : TC.Dat k,
        (TC.defect t.1 j l * TC.defect t.2.2 v v' * TC.defect t.2.1 i' i) •
          (envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) *
            envSlotOp P s (liftTagOp κ (fwdTagMat l v u a))) := by
  ext e' e
  have hstep_f : ∀ (D_1 : CMatrix (TC.Dat k)) (c : Change) (s₀ : Fin P.L)
      (u' v' p₁' p₂' : TC.Dat k) (e₁ e₂ : LowEnv P k κ),
      auxBlock (stepOp P k κ c s₀ * auxFilter P k κ D_1) (u', v') (p₁', p₂') e₁ e₂ =
      (2 ^ k : ℂ)⁻¹ * ∑ mid : TC.Dat k, D_1 p₂' mid *
        envSlotOp P s₀ (liftTagOp κ (stepTagMat c p₁' mid u' v')) e₁ e₂ := by
    intro D_1 c s₀ u' v' p₁' p₂' e₁ e₂
    simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, auxFilter,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single p₁']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mid _ => ?_
      rw [Finset.sum_eq_single e₂]
      · simp only [↓reduceIte, one_mul, mul_one]
        have hstar : star ((2 ^ k : ℂ)⁻¹) = (2 ^ k : ℂ)⁻¹ := by simp
        cases c with
        | fwdA =>
          rw [stepTagMat, fwdTagMat, envSlotOp_liftTagOp_eq]
          simp only [stepOp, stepOpFwdA, Matrix.of_apply, TagLab.toLab1]; split_ifs <;> ring
        | fwdB =>
          rw [stepTagMat, fwdTagMat, envSlotOp_liftTagOp_eq]
          simp only [stepOp, stepOpFwdB, Matrix.of_apply, TagLab.toLab1]; split_ifs <;> ring
        | revA =>
          rw [stepTagMat, revTagMat, envSlotOp_liftTagOp_eq]
          simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdA, Matrix.of_apply,
            TagLab.toLab1, apply_ite star, hstar, star_zero]
          by_cases h : (∀ s' : Fin P.L, s' ≠ s₀ → e₁ s' = e₂ s') ∧
              e₁ s₀ = some (slotLab P s₀ (.tagC p₁' u')) ∧
              e₂ s₀ = some (slotLab P s₀ (.tagP v' mid))
          · rw [if_pos ⟨fun s' hs' => (h.1 s' hs').symm, h.2.2, h.2.1⟩, if_pos h]; ring
          · rw [if_neg (fun h' => h ⟨fun s' hs' => (h'.1 s' hs').symm, h'.2.2, h'.2.1⟩),
              if_neg h]; ring
        | revB =>
          rw [stepTagMat, revTagMat, envSlotOp_liftTagOp_eq]
          simp only [stepOp, Matrix.conjTranspose_apply, stepOpFwdB, Matrix.of_apply,
            TagLab.toLab1, apply_ite star, hstar, star_zero]
          by_cases h : (∀ s' : Fin P.L, s' ≠ s₀ → e₁ s' = e₂ s') ∧
              e₁ s₀ = some (slotLab P s₀ (.tagC mid u')) ∧
              e₂ s₀ = some (slotLab P s₀ (.tagP v' p₁'))
          · rw [if_pos ⟨fun s' hs' => (h.1 s' hs').symm, h.2.2, h.2.1⟩, if_pos h]; ring
          · rw [if_neg (fun h' => h ⟨fun s' hs' => (h'.1 s' hs').symm, h'.2.2, h'.2.1⟩),
              if_neg h]; ring
      · intro e'' _ he''; simp [he'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero fun mid _ =>
        Finset.sum_eq_zero fun e'' _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY : auxBlock (auxFilter P k κ (TC.defect t.2.1) *
      (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
        (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1)))) (g, i) (a, j) e' e =
      ∑ i' : TC.Dat k, TC.defect t.2.1 i' i *
        auxBlock (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
          (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1))) (g, i') (a, j) e' e := by
    simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, auxFilter,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_eq_single e']
      · simp
      · intro e'' _ he''; simp [he''.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro g' _ hg'; exact Finset.sum_eq_zero fun i' _ =>
        Finset.sum_eq_zero fun e'' _ => by simp [hg'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hY]
  have hstep_b : ∀ (a' b' : Aux k) (e₁ e₂ : LowEnv P k κ),
      auxBlock (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
        (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1))) a' b' e₁ e₂ =
      ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ e'' : LowEnv P k κ,
        auxBlock (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2)) a' (u, v) e₁ e'' *
          auxBlock (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1)) (u, v) b' e'' e₂ :=
    fun a' b' e₁ e₂ => by
      rw [auxBlock_mul]
      simp only [Matrix.sum_apply, Matrix.mul_apply]
  simp_rw [hstep_b, hstep_f]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, stepTagMat]
  trans ∑ i' : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ l : TC.Dat k,
      ((2 ^ k : ℂ)⁻¹) ^ 2 *
        (TC.defect t.1 j l * TC.defect t.2.2 v v' * TC.defect t.2.1 i' i *
          (envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) *
            envSlotOp P s (liftTagOp κ (fwdTagMat l v u a))) e' e)
  · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    have hpull :
        ∑ e'' : LowEnv P k κ,
          ∑ v' : TC.Dat k, ∑ l : TC.Dat k,
            TC.defect t.2.1 i' i *
              ((2 ^ k : ℂ)⁻¹ * (TC.defect t.2.2 v v' *
                envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) e' e'') *
              ((2 ^ k : ℂ)⁻¹ * (TC.defect t.1 j l *
                envSlotOp P s (liftTagOp κ (fwdTagMat l v u a)) e'' e))) =
        ∑ v' : TC.Dat k, ∑ l : TC.Dat k,
          ((2 ^ k : ℂ)⁻¹) ^ 2 *
            (TC.defect t.1 j l * TC.defect t.2.2 v v' * TC.defect t.2.1 i' i *
              ∑ e'' : LowEnv P k κ,
                envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) e' e'' *
                  envSlotOp P s (liftTagOp κ (fwdTagMat l v u a)) e'' e) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e'' _ => by ring
    rw [show (∑ v' : TC.Dat k, ∑ l : TC.Dat k,
        ((2 ^ k : ℂ)⁻¹) ^ 2 *
          (TC.defect t.1 j l * TC.defect t.2.2 v v' * TC.defect t.2.1 i' i *
            (envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) *
              envSlotOp P s (liftTagOp κ (fwdTagMat l v u a))) e' e)) =
        ∑ v' : TC.Dat k, ∑ l : TC.Dat k,
          ((2 ^ k : ℂ)⁻¹) ^ 2 *
            (TC.defect t.1 j l * TC.defect t.2.2 v v' * TC.defect t.2.1 i' i *
              ∑ e'' : LowEnv P k κ,
                envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) e' e'' *
                  envSlotOp P s (liftTagOp κ (fwdTagMat l v u a)) e'' e) from by
      simp_rw [Matrix.mul_apply]]
    rw [← hpull]
    refine Finset.sum_congr rfl fun e'' _ => ?_
    rw [Finset.sum_comm]
  · conv_lhs =>
      arg 2; ext i'; arg 2; ext u; arg 2; ext v; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i'; arg 2; ext u; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm

private theorem card_unused_rows {κ : Type} [Fintype κ] [DecidableEq κ] (w : List Change)
    (rows : Fin w.length → κ) (hrows : rows ∈ validRowTuples κ w) (m : HiddenMat) :
    (Finset.univ.filter fun hr : κ => ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)).card =
      Fintype.card κ - usedCount w m := by
  have hinj : Function.Injective fun q : Fin w.length => (w[q].inMat, rows q) :=
    (Finset.mem_filter.mp hrows).2
  let usedIdx : Finset (Fin w.length) := Finset.univ.filter fun q => w[q].inMat = m
  let usedRows : Finset κ := usedIdx.image rows
  have hcompl : (Finset.univ.filter fun hr : κ => ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)) =
      Finset.univ \ usedRows := by
    ext hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, usedRows,
      Finset.mem_image, usedIdx, not_exists, not_and]
    constructor
    · intro h q hqm hqr; exact h q (Prod.ext hqm hqr)
    · intro h q heq; exact h q (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  congr 1
  rw [Finset.card_image_of_injOn]
  · simp only [usedIdx, usedCount]
    clear usedRows hcompl hinj rows hrows
    induction w with
    | nil => simp
    | cons c cs ih =>
      simp only [List.length_cons, List.filter_cons]
      have hcard : (Finset.univ.filter fun q : Fin (cs.length + 1) => (c :: cs)[q].inMat = m).card =
          (if c.inMat = m then 1 else 0) +
            (Finset.univ.filter fun q : Fin cs.length => cs[q].inMat = m).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Finset.card_eq_sum_ones, Finset.sum_filter]
        rfl
      rw [hcard, ih]
      by_cases h : c.inMat = m <;> simp [h] <;> omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, usedIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (Prod.ext (ha.trans hb.symm) hab)

end LAppSequencesAux

/-- Row-weight averaging bridges `openTermInner` (random row filters) to `openWordPolySum`
(distinct-row polynomial sum). -/
theorem openTermInner_eq_poly (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) (w : List Change) :
    ((changeFactor ηA ηB k w : ℝ) : ℂ) *
        openTermInner P S pA ηA pB ηB r baseCfg w (t, UV) =
      evalHidden t (openWordPolySum P κ S pA ηA pB ηB r UV baseCfg w) := by
  rw [LAppSequencesAux.openTermInner_eq_sum_rows, openWordPolySum, evalHidden_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [evalHidden_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rows hrows => ?_
  simp only [LAppSequencesAux.openIntegrandLin, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, evalHidden_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [LAppSequencesAux.masked_inner_eq_unmasked P hBase]
  rw [← LAppSequencesAux.stepsChainOp_stepsList P κ t w s rows]
  have hhs := (Finset.mem_filter.mp hs).2
  have hNodup : ((stepsList w s rows).map fun x => x.2.1).Nodup := by
    have hmap : (stepsList w s rows).map (fun x => x.2.1) = List.ofFn s := by
      rw [stepsList, List.map_ofFn]; rfl
    rw [hmap, List.nodup_ofFn]
    exact hhs.1
  have hOpen : ∀ x ∈ stepsList w s rows, (baseCfg x.2.1).isOpen = true := by
    intro x hx
    rw [stepsList, List.mem_ofFn] at hx
    rcases hx with ⟨q, rfl⟩
    exact (Finset.mem_filter.mp (hhs.2 q)).2
  have hsc := LAppSequencesAux.stepsScale_stepsList ηA ηB k w s rows
  rw [evalHidden_mul, evalHidden_mul, evalHidden_X, evalHidden_X, hiddenVal_varCnj,
    hiddenVal_varEnt]
  have hY : LC.Theta1.Y (t, UV) g i =
      (hiddenMatOf t .Y : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl g) (.inl i) := rfl
  have hB : star (TC.block (hiddenMatOf t (pendingMat w)) p₁ p₂) =
      star ((hiddenMatOf t (pendingMat w) : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ)
        (.inl p₁) (.inl p₂)) := rfl
  rw [hY, hB]
  have hev' := LAppSequencesAux.eval_openAccPoly_eq_inner P S (pA := pA) (pB := pB) (r := r)
    hηA hηB t UV a i g j
    (stepsList w s rows) (fun r' => (baseCfg r').toLabOp κ) baseCfg
    (LAppSequencesAux.validBaseCfg_toLabOp P hBase)
    (fun r' ho => ⟨rfl, LAppSequencesAux.labOp_open_of_isOpen (hBase r') ho⟩)
    (fun r' ho => by
      change (baseCfg r').toLabOp κ * (baseCfg r').toLabOp κ = (baseCfg r').toLabOp κ
      exact LAppSequencesAux.labOp_mul_self_of_valid (LAppSequencesAux.validBaseCfg_toLabOp P hBase r'))
    hOpen hNodup a j p₁ p₂
  rw [hsc] at hev'
  rw [← hev']
  simp only [baseEnvMask]
  ring

/-- Row-weight averaging bridges `closedTermInner` (random row filters) to `closedWordPolySum`
(distinct-row polynomial sum). -/
theorem closedTermInner_eq_poly (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (t : TC.HiddenTriple (TC.Dat k) κ) (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) (w : List Change) :
    ((changeFactor ηA ηB k w : ℝ) : ℂ) *
        closedTermInner P S pA ηA pB ηB r baseCfg w (t, UV) =
      evalHidden t (closedWordPolySum P κ S pA ηA pB ηB r UV baseCfg w) := by
  rw [LAppSequencesAux.closedTermInner_eq_sum_rows, closedWordPolySum, evalHidden_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [evalHidden_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rows hrows => ?_
  simp only [LAppSequencesAux.closedIntegrandLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [liftFREnv_rearrange_eq_sum, Finset.mul_sum, evalHidden_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, evalHidden_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, evalHidden_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, evalHidden_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalHidden_sum]
  have hblk :
      auxBlock
        (auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf t .Y)) (rows (Fin.last w.length))) *
          wordChainOp P k κ w s fun q =>
            defectRow (TC.hiddenRows (hiddenMatOf t w[q].inMat)) (rows q.castSucc))
        (g, i) (a, j) =
      ∑ p₂ : TC.Dat k,
        evalHidden t (rowFactorPoly .Y (rows (Fin.last w.length)) p₂ i) •
          auxBlock (wordChainOp P k κ w s fun q =>
            defectRow (TC.hiddenRows (hiddenMatOf t w[q].inMat)) (rows q.castSucc))
            (g, p₂) (a, j) := by
    ext e' e
    simp only [auxBlock, Matrix.of_apply, Matrix.mul_apply, auxFilter, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.transpose_apply, defectRow_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, evalHidden_rowFactorPoly]
    have hhr : ∀ (r' : κ) (j : TC.Dat k),
        TC.hiddenRows (hiddenMatOf t .Y) r' j =
          (hiddenMatOf t .Y : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inr r') (.inl j) :=
      fun _ _ => rfl
    simp_rw [hhr]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_eq_single e']
      · simp
      · intro e'' _ he''; simp [he''.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro g' _ hg'
      exact Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun e'' _ => by simp [hg'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hblk, LAppSequencesAux.liftEnv_sum, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [LAppSequencesAux.liftEnv_smul, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [LAppSequencesAux.masked_inner_eq_unmasked P hBase]
  have hinit : (fun q : Fin w.length =>
      defectRow (TC.hiddenRows (hiddenMatOf t w[q].inMat)) (rows q.castSucc)) =
      fun q => defectRow (TC.hiddenRows (hiddenMatOf t w[q].inMat)) (Fin.init rows q) := rfl
  rw [hinit, ← LAppSequencesAux.stepsChainOp_stepsList P κ t w s (Fin.init rows)]
  have hhs := (Finset.mem_filter.mp hs).2
  have hNodup : ((stepsList w s (Fin.init rows)).map fun x => x.2.1).Nodup := by
    have hmap : (stepsList w s (Fin.init rows)).map (fun x => x.2.1) = List.ofFn s := by
      rw [stepsList, List.map_ofFn]; rfl
    rw [hmap, List.nodup_ofFn]
    exact hhs.1
  have hOpen : ∀ x ∈ stepsList w s (Fin.init rows), (baseCfg x.2.1).isOpen = true := by
    intro x hx
    rw [stepsList, List.mem_ofFn] at hx
    rcases hx with ⟨q, rfl⟩
    exact (Finset.mem_filter.mp (hhs.2 q)).2
  have hev := LAppSequencesAux.eval_openAccPoly_eq_inner P S (pA := pA) (pB := pB) (r := r)
    hηA hηB t UV a i g j
    (stepsList w s (Fin.init rows)) (fun r' => (baseCfg r').toLabOp κ) baseCfg
    (LAppSequencesAux.validBaseCfg_toLabOp P hBase)
    (fun r' ho => ⟨rfl, LAppSequencesAux.labOp_open_of_isOpen (hBase r') ho⟩)
    (fun r' ho => by
      change (baseCfg r').toLabOp κ * (baseCfg r').toLabOp κ = (baseCfg r').toLabOp κ
      exact LAppSequencesAux.labOp_mul_self_of_valid (LAppSequencesAux.validBaseCfg_toLabOp P hBase r'))
    hOpen hNodup a j g p₂
  rw [LAppSequencesAux.stepsScale_stepsList] at hev
  rw [evalHidden_mul, ← hev]
  simp only [baseEnvMask]
  ring

theorem continuous_openTermInner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) :
    Continuous fun θ : LC.Theta1 k κ => openTermInner P S pA ηA pB ηB r baseCfg w θ := by
  have heq : (fun θ => openTermInner P S pA ηA pB ηB r baseCfg w θ) =
      fun θ => ∑ s ∈ validSlotTuples P baseCfg w, ∑ rows ∈ validRowTuples κ w,
        ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k,
            star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂) * θ.Y g i *
              (star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
                (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
                  (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
                  liftEnv P k κ (auxBlock (wordChainOp P k κ w s fun q =>
                    defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q))
                    (p₁, p₂) (a, j))) *ᵥ
                 (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ))) :=
    funext fun θ => LAppSequencesAux.openTermInner_eq_sum_rows P S pA ηA pB ηB r baseCfg w θ
  rw [heq]
  have hdef : ∀ (m : HiddenMat) (hr : κ), Continuous fun θ : LC.Theta1 k κ =>
      defectRow (TC.hiddenRows (hiddenMatOf θ.1 m)) hr := fun m hr => by
    refine continuous_matrix fun j l => ?_
    have hH : Continuous fun θ : LC.Theta1 k κ =>
        TC.hiddenRows (hiddenMatOf θ.1 m) hr j :=
      (TC.continuous_hiddenRows.comp ((continuous_hiddenMatOf m).comp continuous_fst)).matrix_elem hr j
    have hH' : Continuous fun θ : LC.Theta1 k κ =>
        TC.hiddenRows (hiddenMatOf θ.1 m) hr l :=
      (TC.continuous_hiddenRows.comp ((continuous_hiddenMatOf m).comp continuous_fst)).matrix_elem hr l
    exact hH.star.mul hH'
  have hcont_mul : ∀ {α : Type} [Fintype α] [DecidableEq α]
      {f g : LC.Theta1 k κ → CMatrix α},
      Continuous f → Continuous g → Continuous fun θ => f θ * g θ := fun hf hg =>
    continuous_matrix fun i j => by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => (hf.matrix_elem i x).mul (hg.matrix_elem x j)
  have hcont_mulVec : ∀ {α : Type} [Fintype α] [DecidableEq α]
      {f : LC.Theta1 k κ → CMatrix α} {v : LC.Theta1 k κ → α → ℂ},
      Continuous f → Continuous v → Continuous fun θ => f θ *ᵥ v θ := fun hf hv =>
    continuous_pi fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).mul ((continuous_apply j).comp hv)
  have hcont_list : ∀ (l : List (LC.Theta1 k κ → CMatrix (AuxEnv P k κ))),
      (∀ f ∈ l, Continuous f) → Continuous fun θ => listProdRev (l.map fun f => f θ) := by
    intro l hl
    induction l with
    | nil => exact continuous_const
    | cons f fs ih =>
      simp only [List.map_cons, listProdRev]
      exact hcont_mul (ih fun g hg => hl g (by simp [hg])) (hl f (by simp))
  have hcont_chain : ∀ (s : Fin w.length → Fin P.L) (rows : Fin w.length → κ),
      Continuous fun θ : LC.Theta1 k κ => wordChainOp P k κ w s fun q =>
        defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q) := fun s rows => by
    have hL : (fun θ : LC.Theta1 k κ => wordChainOp P k κ w s fun q =>
        defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q)) =
      fun θ => listProdRev ((List.ofFn fun q : Fin w.length =>
        fun θ' : LC.Theta1 k κ => stepOp P k κ w[q] (s q) *
          auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ'.1 w[q].inMat)) (rows q))).map
        fun f => f θ) := by
      funext θ; simp [wordChainOp, List.map_ofFn, Function.comp_def]
    rw [hL]
    refine hcont_list _ fun f hf => ?_
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨q, rfl⟩
    refine hcont_mul (α := AuxEnv P k κ) continuous_const
      (continuous_matrix fun p' p => ?_)
    simp only [auxFilter, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    exact (continuous_const.mul ((hdef w[q].inMat (rows q)).matrix_elem p.1.2 p'.1.2)).mul continuous_const
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun rows _ =>
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun p₁ _ => continuous_finsetSum _ fun p₂ _ => ?_
  have hb : Continuous fun θ : LC.Theta1 k κ =>
      star (TC.block (hiddenMatOf θ.1 (pendingMat w)) p₁ p₂) :=
    ((TC.continuous_block.comp ((continuous_hiddenMatOf (pendingMat w)).comp
      continuous_fst)).matrix_elem p₁ p₂).star
  have hY : Continuous fun θ : LC.Theta1 k κ => θ.Y g i :=
    (TC.continuous_block.comp ((continuous_hiddenMatOf .Y).comp continuous_fst)).matrix_elem g i
  have hψf : Continuous fun θ : LC.Theta1 k κ =>
      star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) :=
    (hcont_mulVec (α := PsiCfg P k κ) continuous_const (continuous_ψ P S pA ηA pB ηB r false)).star
  have hψt : Continuous fun θ : LC.Theta1 k κ =>
      basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ :=
    hcont_mulVec (α := PsiCfg P k κ) continuous_const (continuous_ψ P S pA ηA pB ηB r true)
  have hmat : Continuous fun θ : LC.Theta1 k κ =>
      (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        liftEnv P k κ (auxBlock (wordChainOp P k κ w s fun q =>
          defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q)) (p₁, p₂) (a, j)) := by
    refine hcont_mul (α := PsiCfg P k κ) continuous_const (continuous_matrix fun ω' ω => ?_)
    simp only [liftEnv, auxBlock, Matrix.of_apply]
    split_ifs
    · exact (hcont_chain s rows).matrix_elem ((p₁, p₂), ω'.2.2) ((a, j), ω.2.2)
    · exact continuous_const
  have hdot : Continuous fun θ : LC.Theta1 k κ =>
      star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
        (((psiRegs P k κ).op1 .out (Matrix.single g a 1) *
          (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
          liftEnv P k κ (auxBlock (wordChainOp P k κ w s fun q =>
            defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q)) (p₁, p₂) (a, j))) *ᵥ
         (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)) :=
    continuous_finsetSum _ fun ω _ =>
      ((continuous_apply ω).comp hψf).mul
        ((continuous_apply ω).comp (hcont_mulVec (α := PsiCfg P k κ) hmat hψt))
  exact (hb.mul hY).mul hdot

theorem continuous_closedTermInner (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) (w : List Change) :
    Continuous fun θ : LC.Theta1 k κ => closedTermInner P S pA ηA pB ηB r baseCfg w θ := by
  have heq : (fun θ => closedTermInner P S pA ηA pB ηB r baseCfg w θ) =
      fun θ => ∑ s ∈ validSlotTuples P baseCfg w, ∑ rows ∈ validClosedRowTuples κ w,
        star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) ⬝ᵥ
          (liftFREnv P k κ (rearrange
            (auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ.1 .Y))
                (rows (Fin.last w.length))) *
              wordChainOp P k κ w s fun q =>
                defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc))) *ᵥ
           (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)) :=
    funext fun θ => LAppSequencesAux.closedTermInner_eq_sum_rows P S pA ηA pB ηB r baseCfg w θ
  rw [heq]
  have hdef : ∀ (m : HiddenMat) (hr : κ), Continuous fun θ : LC.Theta1 k κ =>
      defectRow (TC.hiddenRows (hiddenMatOf θ.1 m)) hr := fun m hr => by
    refine continuous_matrix fun j l => ?_
    have hH : Continuous fun θ : LC.Theta1 k κ => TC.hiddenRows (hiddenMatOf θ.1 m) hr j :=
      (TC.continuous_hiddenRows.comp ((continuous_hiddenMatOf m).comp continuous_fst)).matrix_elem hr j
    have hH' : Continuous fun θ : LC.Theta1 k κ => TC.hiddenRows (hiddenMatOf θ.1 m) hr l :=
      (TC.continuous_hiddenRows.comp ((continuous_hiddenMatOf m).comp continuous_fst)).matrix_elem hr l
    exact hH.star.mul hH'
  have hcont_mul : ∀ {α : Type} [Fintype α] [DecidableEq α]
      {f g : LC.Theta1 k κ → CMatrix α},
      Continuous f → Continuous g → Continuous fun θ => f θ * g θ := fun hf hg =>
    continuous_matrix fun i j => by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => (hf.matrix_elem i x).mul (hg.matrix_elem x j)
  have hcont_mulVec : ∀ {α : Type} [Fintype α] [DecidableEq α]
      {f : LC.Theta1 k κ → CMatrix α} {v : LC.Theta1 k κ → α → ℂ},
      Continuous f → Continuous v → Continuous fun θ => f θ *ᵥ v θ := fun hf hv =>
    continuous_pi fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).mul ((continuous_apply j).comp hv)
  have hcont_list : ∀ (l : List (LC.Theta1 k κ → CMatrix (AuxEnv P k κ))),
      (∀ f ∈ l, Continuous f) → Continuous fun θ => listProdRev (l.map fun f => f θ) := by
    intro l hl
    induction l with
    | nil => exact continuous_const
    | cons f fs ih =>
      simp only [List.map_cons, listProdRev]
      exact hcont_mul (ih fun g hg => hl g (by simp [hg])) (hl f (by simp))
  have hcont_auxF : ∀ (m : HiddenMat) (hr : κ), Continuous fun θ : LC.Theta1 k κ =>
      auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ.1 m)) hr) := fun m hr =>
    continuous_matrix fun p' p => by
      simp only [auxFilter, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      exact (continuous_const.mul ((hdef m hr).matrix_elem p.1.2 p'.1.2)).mul continuous_const
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun rows _ => ?_
  have hcont_chain : Continuous fun θ : LC.Theta1 k κ => wordChainOp P k κ w s fun q =>
      defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc) := by
    have hL : (fun θ : LC.Theta1 k κ => wordChainOp P k κ w s fun q =>
        defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc)) =
      fun θ => listProdRev ((List.ofFn fun q : Fin w.length =>
        fun θ' : LC.Theta1 k κ => stepOp P k κ w[q] (s q) *
          auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ'.1 w[q].inMat)) (rows q.castSucc))).map
        fun f => f θ) := by
      funext θ; simp [wordChainOp, List.map_ofFn, Function.comp_def]
    rw [hL]
    refine hcont_list _ fun f hf => ?_
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨q, rfl⟩
    exact hcont_mul (α := AuxEnv P k κ) continuous_const (hcont_auxF w[q].inMat (rows q.castSucc))
  have hcont_W := hcont_mul (α := AuxEnv P k κ) (hcont_auxF .Y (rows (Fin.last w.length))) hcont_chain
  have hcont_mat : Continuous fun θ : LC.Theta1 k κ =>
      liftFREnv P k κ (rearrange
        (auxFilter P k κ (defectRow (TC.hiddenRows (hiddenMatOf θ.1 .Y))
            (rows (Fin.last w.length))) *
          wordChainOp P k κ w s fun q =>
            defectRow (TC.hiddenRows (hiddenMatOf θ.1 w[q].inMat)) (rows q.castSucc))) :=
    continuous_matrix fun ω' ω => by
      simp only [liftFREnv, rearrange, Matrix.of_apply]
      split_ifs
      · exact hcont_W.matrix_elem ((ω'.1.1.1, ω.2.1.2.1), ω'.2.2) ((ω.1.1.1, ω'.2.1.2.1), ω.2.2)
      · exact continuous_const
  have hψf : Continuous fun θ : LC.Theta1 k κ =>
      star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ) :=
    (hcont_mulVec (α := PsiCfg P k κ) continuous_const (continuous_ψ P S pA ηA pB ηB r false)).star
  have hψt : Continuous fun θ : LC.Theta1 k κ =>
      basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ :=
    hcont_mulVec (α := PsiCfg P k κ) continuous_const (continuous_ψ P S pA ηA pB ηB r true)
  exact continuous_finsetSum _ fun ω _ =>
    ((continuous_apply ω).comp hψf).mul
      ((continuous_apply ω).comp (hcont_mulVec (α := PsiCfg P k κ) hcont_mat hψt))

theorem continuous_maskScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (baseCfg : Fin P.L → SlotInsert k) :
    Continuous fun θ : LC.Theta1 k κ => maskScore P S pA ηA pB ηB r baseCfg θ := by
  unfold maskScore
  have hcont_mulVec : ∀ {α : Type} [Fintype α] [DecidableEq α]
      {f : LC.Theta1 k κ → CMatrix α} {v : LC.Theta1 k κ → α → ℂ},
      Continuous f → Continuous v → Continuous fun θ => f θ *ᵥ v θ := fun hf hv =>
    continuous_pi fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).mul ((continuous_apply j).comp hv)
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun j _ => ?_
  have hX : Continuous fun θ : LC.Theta1 k κ => star (θ.X a j) :=
    (TC.continuous_block.comp ((continuous_hiddenMatOf .X).comp continuous_fst) |>.matrix_elem a j).star
  have hY : Continuous fun θ : LC.Theta1 k κ => θ.Y g i :=
    TC.continuous_block.comp ((continuous_hiddenMatOf .Y).comp continuous_fst) |>.matrix_elem g i
  have hcw : Continuous fun θ : LC.Theta1 k κ =>
      crossWith P S pA ηA pB ηB r θ (fun s => (baseCfg s).toLabOp κ) (a, i) (g, j) := by
    simp_rw [crossWith_eq_inner]
    have hψf : Continuous fun θ : LC.Theta1 k κ => star (ψ P S pA ηA pB ηB r false θ) :=
      (continuous_ψ P S pA ηA pB ηB r false).star
    have hψt := hcont_mulVec (α := PsiCfg P k κ)
      (f := fun _ => (psiRegs P k κ).op1 .out (Matrix.single g a 1) *
        (psiRegs P k κ).op1 .ref (Matrix.single j i 1) *
        envProdOp P fun s => (baseCfg s).toLabOp κ)
      continuous_const
      (continuous_ψ P S pA ηA pB ηB r true)
    exact continuous_finsetSum _ fun ω _ =>
      ((continuous_apply ω).comp hψf).mul ((continuous_apply ω).comp hψt)
  exact (hX.mul hY).mul hcw

/-- Base case (`w = []`): the length-0 open term is the expected masked score. -/
theorem openTermFixedUV_nil (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg [] =
      ∫ t, maskScore P S pA ηA pB ηB r baseCfg (t, UV) ∂TC.haarTriple (TC.Dat k) κ := by
  rw [openTermFixedUV, seqScalarOpen_nil, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hconst : ∀ θ_row : HiddenMat × κ → ℝ,
      openTermIntegrand P S pA ηA pB ηB r baseCfg [] (t, UV) θ_row =
        maskScore P S pA ηA pB ηB r baseCfg (t, UV) := by
    intro θ_row
    simp only [openTermIntegrand, maskScore, wordOpDistinct_nil, pendingMat_nil]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single j]
      · congr 1
        have hblk : auxBlock (1 : CMatrix (AuxEnv P k κ)) (a, j) (a, j) = 1 := by
          ext e' e; simp [auxBlock, Matrix.one_apply]
        rw [hblk, LAppSequencesAux.masked_inner_eq_unmasked P hBase, Matrix.mul_one,
          LAppSequencesAux.baseEnvMask_mul_self P hBase, baseEnvMask, liftEnv_envMaskOp,
          crossWith_eq_inner]
      · intro p₂ _ hp₂
        have hblk : auxBlock (1 : CMatrix (AuxEnv P k κ)) (a, p₂) (a, j) = 0 := by
          ext e' e; simp [auxBlock, hp₂]
        simp [hblk, LAppSequencesAux.liftEnv_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p₁ _ hp₁
      exact Finset.sum_eq_zero fun p₂ _ => by
        have hblk : auxBlock (1 : CMatrix (AuxEnv P k κ)) (p₁, p₂) (a, j) = 0 := by
          ext e' e; simp [auxBlock, hp₁]
        simp [hblk, LAppSequencesAux.liftEnv_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold openTermInner
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- **One-step Haar IBP recurrence**: expanding an open valid word `w` averages `(eq:haaribp)`
over the unused hidden rows of `pendingMat w`, closing when `pendingMat w = .Y` and differentiating
`crossPoly` into the extensions `nextWords w`. -/
theorem openTermFixedUV_step (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {w : List Change} (hw : ValidWord w)
    (hrows : usedCount w (pendingMat w) < Fintype.card κ) :
    openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w =
      (if pendingMat w = .Y then seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w else 0) +
        ∑ w' ∈ nextWords w, openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w' := by
  have hηA_cc : ηA ∈ Set.Icc (0 : ℝ) 1 := ⟨hηA.1, hηA.2.le⟩
  have hηB_cc : ηB ∈ Set.Icc (0 : ℝ) 1 := ⟨hηB.1, hηB.2.le⟩
  have hint_eval : ∀ g : MvPolynomial (HiddenVar k κ) ℂ,
      Integrable (fun t : TC.HiddenTriple (TC.Dat k) κ => evalHidden t g)
        (TC.haarTriple (TC.Dat k) κ) := fun g =>
    LC.integrable_compact_of_continuous _ (continuous_evalHidden g)
  have hint_blk : ∀ (m : HiddenMat) (p₁ p₂ : TC.Dat k) (g : MvPolynomial (HiddenVar k κ) ℂ),
      Integrable (fun t : TC.HiddenTriple (TC.Dat k) κ =>
        star (TC.block (hiddenMatOf t m) p₁ p₂) * evalHidden t g)
        (TC.haarTriple (TC.Dat k) κ) := fun m p₁ p₂ g =>
    LC.integrable_compact_of_continuous _
      (((TC.continuous_block.comp (continuous_hiddenMatOf m)).matrix_elem p₁ p₂).star.mul
        (continuous_evalHidden g))
  let m : HiddenMat := pendingMat w
  let r_h : ℕ := Fintype.card κ
  let invK : ℂ := ((r_h - usedCount w m : ℕ) : ℂ)⁻¹
  have hopen_rw : ∀ (u : List Change),
      openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg u =
        ((rowDenomOpen r_h u : ℝ) : ℂ) *
          ∫ t, evalHidden t (openWordPolySum P κ S pA ηA pB ηB r UV baseCfg u)
            ∂TC.haarTriple (TC.Dat k) κ := fun u => by
    rw [openTermFixedUV, seqScalarOpen, mul_comm (changeFactor ηA ηB k u),
      Complex.ofReal_mul, mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact openTermInner_eq_poly P S hηA_cc hηB_cc t UV hBase u
  have hclosed_rw :
      seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w =
        ((rowDenomClosed r_h w : ℝ) : ℂ) *
          ∫ t, evalHidden t (closedWordPolySum P κ S pA ηA pB ηB r UV baseCfg w)
            ∂TC.haarTriple (TC.Dat k) κ := by
    rw [seqTermFixedUV, seqScalarClosed, mul_comm (changeFactor ηA ηB k w),
      Complex.ofReal_mul, mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact closedTermInner_eq_poly P S hηA_cc hηB_cc t UV hBase w
  have hstep_poly :
      ∫ t, evalHidden t (openWordPolySum P κ S pA ηA pB ηB r UV baseCfg w)
          ∂TC.haarTriple (TC.Dat k) κ =
        invK *
          ((if m = .Y then
              ∫ t, evalHidden t (closedWordPolySum P κ S pA ηA pB ηB r UV baseCfg w)
                ∂TC.haarTriple (TC.Dat k) κ
            else 0) +
           ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
             ∫ t, evalHidden t (openWordPolySum P κ S pA ηA pB ηB r UV baseCfg (w ++ [c]))
               ∂TC.haarTriple (TC.Dat k) κ) := by
    rw [openWordPolySum]
    conv_lhs => arg 2; ext t; rw [evalHidden_sum]
    rw [integral_finsetSum _ fun s _ => hint_eval _]
    have hK_step : ∀ s ∈ validSlotTuples P baseCfg w,
        ∀ rows ∈ validRowTuples κ w,
        ∀ (a i g j p₁ p₂ : TC.Dat k),
        ∫ t, evalHidden t (MvPolynomial.X (varCnj m (.inl p₁) (.inl p₂)) *
            MvPolynomial.X (varEntY g i) *
            openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂)
          ∂TC.haarTriple (TC.Dat k) κ =
        invK * ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
            ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
          ∑ mid : TC.Dat k,
            ∫ t, evalHidden t (rowFactorPoly m hr p₂ mid *
              MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                (MvPolynomial.X (varEntY g i) *
                  openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂))
              ∂TC.haarTriple (TC.Dat k) κ := by
      intro s _ rows hrows_mem a i g j p₁ p₂
      let K : Finset κ := Finset.univ.filter fun hr : κ =>
        ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)
      have hKcard : K.card = r_h - usedCount w m :=
        LAppSequencesAux.card_unused_rows w rows hrows_mem m
      have hKne : (K.card : ℂ) ≠ 0 := by
        rw [hKcard]
        have hpos : 0 < r_h - usedCount w m := Nat.sub_pos_of_lt hrows
        exact_mod_cast hpos.ne'
      have hterm : ∀ hr ∈ K,
          ∫ t, evalHidden t (MvPolynomial.X (varCnj m (.inl p₁) (.inl p₂)) *
              MvPolynomial.X (varEntY g i) *
              openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂)
            ∂TC.haarTriple (TC.Dat k) κ =
          ∑ mid : TC.Dat k,
            ∫ t, evalHidden t (rowFactorPoly m hr p₂ mid *
              MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                (MvPolynomial.X (varEntY g i) *
                  openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂))
              ∂TC.haarTriple (TC.Dat k) κ := by
        intro hr hhr
        have havoid : ∀ x ∈ stepsList w s rows, (x.1.inMat, x.2.2) ≠ (m, hr) := by
          intro x hx; rw [stepsList, List.mem_ofFn] at hx
          rcases hx with ⟨q, rfl⟩
          exact (Finset.mem_filter.mp hhr).2 q
        have h1 : (chartOf k κ m).AvoidsRow (.inr hr)
            (MvPolynomial.X (varEntY g i) *
              openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂) :=
          HaarChart.AvoidsRow.mul
            ((onlyVisibleVars_X_ent .Y g i).avoidsRow m hr)
            (LAppSequencesAux.openAccPoly_avoidsRow P S pA ηA pB ηB r UV a i g j
              (stepsList w s rows) baseCfg a j p₁ p₂ m hr havoid)
        have h2 : (chartOf k κ m).RowOnlyLeading p₁
            (MvPolynomial.X (varEntY g i) *
              openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂) :=
          HaarChart.RowOnlyLeading.mul
            ((onlyVisibleVars_X_ent .Y g i).rowOnlyLeading m p₁)
            (LAppSequencesAux.openAccPoly_rowOnlyLeading P S pA ηA pB ηB r UV a i g j
              (stepsList w s rows) baseCfg a j p₁ p₂ m p₁)
        have hibp := ibp_mat_poly m p₁ p₂ hr _ h1 h2
        simpa only [evalHidden_mul, evalHidden_X, hiddenVal_varCnj, mul_assoc, TC.block_apply] using hibp
      have hsum := Finset.sum_congr rfl hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      rw [show invK = (K.card : ℂ)⁻¹ by rw [hKcard], ← hsum, inv_mul_cancel_left₀ hKne]
    -- Apply hK_step inside the finite sums and split pderiv_mul into closure + open terms
    let closePoly : MvPolynomial (HiddenVar k κ) ℂ :=
      if m = .Y then closedWordPolySum P κ S pA ηA pB ηB r UV baseCfg w else 0
    let extPoly : MvPolynomial (HiddenVar k κ) ℂ :=
      ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
        openWordPolySum P κ S pA ηA pB ηB r UV baseCfg (w ++ [c])
    have hclose_eq :
        (∑ s ∈ validSlotTuples P baseCfg w, ∑ rows ∈ validRowTuples κ w,
          ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
              ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, ∑ mid : TC.Dat k,
            rowFactorPoly m hr p₂ mid *
              (MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid)) (MvPolynomial.X (varEntY g i)) *
                openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂)) =
        closePoly := by
      by_cases hmY : m = .Y
      · simp only [closePoly, hmY, ↓reduceIte, closedWordPolySum, validClosedRowTuples, validRowTuples]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sum_distinct_rows_snoc (w := fun q : Fin (w.length + 1) =>
            fun hr : κ => (Fin.snoc (α := fun _ => HiddenMat)
              (fun p : Fin w.length => w[p].inMat) .Y q, hr))]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
        refine Finset.sum_congr rfl fun rows _ => ?_
        refine Finset.sum_congr rfl fun hr _ => ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single g]
        · refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [varEntY, MvPolynomial.pderiv_X_self]
          · intro mid _ hmid
            have hne : varEntY (k := k) (κ := κ) g i ≠ varEnt .Y (.inl g) (.inl mid) :=
              fun h => hmid (Sum.inl.inj (varEnt_inj.mp h).2.2).symm
            simp [MvPolynomial.pderiv_X_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p₁ _ hp₁
          refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun mid _ => ?_
          have hne : varEntY (k := k) (κ := κ) g i ≠ varEnt .Y (.inl p₁) (.inl mid) :=
            fun h => hp₁ (Sum.inl.inj (varEnt_inj.mp h).2.1).symm
          simp [MvPolynomial.pderiv_X_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [closePoly, hmY, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun rows _ =>
          Finset.sum_eq_zero fun hr _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p₁ _ =>
          Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun mid _ => ?_
        have hne : varEntY (k := k) (κ := κ) g i ≠ varEnt m (.inl p₁) (.inl mid) :=
          fun h => hmY (varEnt_inj.mp h).1.symm
        simp [MvPolynomial.pderiv_X_of_ne hne]
    have hext_eq :
        (∑ s ∈ validSlotTuples P baseCfg w, ∑ rows ∈ validRowTuples κ w,
          ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
              ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, ∑ mid : TC.Dat k,
            rowFactorPoly m hr p₂ mid *
              (MvPolynomial.X (varEntY g i) *
                MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                  (openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂))) =
        extPoly := by
      simp only [extPoly, openWordPolySum]
      have hlhs_rw : ∀ s ∈ validSlotTuples P baseCfg w, ∀ rows ∈ validRowTuples κ w,
          ∀ hr ∈ Finset.univ.filter (fun hr : κ =>
              ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
          ∀ a i g j,
          (∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, ∑ mid : TC.Dat k,
            rowFactorPoly m hr p₂ mid *
              (MvPolynomial.X (varEntY g i) *
                MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                  (openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂))) =
          ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
            ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
              ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                MvPolynomial.X (varCnj (pendingMat (w ++ [c])) (.inl u) (.inl v)) *
                  MvPolynomial.X (varEntY g i) *
                  openAccPoly P S pA ηA pB ηB r UV a i g j
                    (stepsList (w ++ [c])
                      (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp)))
                      (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))))
                    baseCfg a j u v := by
        intro s _ rows _ hr _ a i g j
        simp_rw [LAppSequencesAux.pderiv_openAccPoly_eq P S hηA.2.ne hηB.2.ne UV a i g j
          (stepsList w s rows) baseCfg a j _ _ _ m]
        have hfilt_eq : ∀ c : Change,
            (Finset.univ.filter fun s_new : Fin P.L =>
              s_new ∈ slotSet P c.box ∧ (baseCfg s_new).isOpen = true ∧
                s_new ∉ (stepsList w s rows).map fun x => x.2.1) =
            (openSlots P baseCfg c.box).filter fun s_new => ∀ q : Fin w.length, s q ≠ s_new := by
          intro c; ext s_new
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, openSlots, stepsList,
            List.map_ofFn, List.mem_ofFn, not_exists]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        simp_rw [hfilt_eq, Finset.mul_sum]
        simp_rw [Finset.sum_comm (t := Finset.univ.filter fun c : Change => c.inMat = m)]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcm : c.inMat = m := (Finset.mem_filter.mp hc).2
        simp_rw [Finset.sum_comm (t := (openSlots P baseCfg c.box).filter fun s_new =>
          ∀ q : Fin w.length, s q ≠ s_new)]
        refine Finset.sum_congr rfl fun s_new hs_new => ?_
        have hnot : s_new ∉ (stepsList w s rows).map fun x => x.2.1 := by
          simp only [stepsList, List.map_ofFn, List.mem_ofFn, not_exists]
          exact (Finset.mem_filter.mp hs_new).2
        have hsteps_snoc := LAppSequencesAux.stepsList_snoc w s rows c s_new hr
        simp_rw [hsteps_snoc, pendingMat_concat, ← hcm,
          LAppSequencesAux.openAccPoly_concat P S pA ηA pB ηB r UV a i g j
            (stepsList w s rows) baseCfg c s_new hr hnot a j _ _,
          Finset.mul_sum]
        conv_lhs =>
          arg 2; ext p₁; arg 2; ext p₂; rw [Finset.sum_comm]
          arg 2; ext u; rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext p₁; rw [Finset.sum_comm]
          arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun p₁ _ =>
          Finset.sum_congr rfl fun p₂ _ =>
          Finset.sum_congr rfl fun mid _ => by ring
      trans ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
          ∑ s ∈ validSlotTuples P baseCfg w,
          ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
          ∑ rows ∈ validRowTuples κ w,
          ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
              ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (c.inMat, hr)),
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            MvPolynomial.X (varCnj (pendingMat (w ++ [c])) (.inl u) (.inl v)) *
              MvPolynomial.X (varEntY g i) *
              openAccPoly P S pA ηA pB ηB r UV a i g j
                (stepsList (w ++ [c])
                  (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp)))
                  (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))))
                baseCfg a j u v
      · trans ∑ s ∈ validSlotTuples P baseCfg w,
            ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
            ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
            ∑ rows ∈ validRowTuples κ w,
            ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
                ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (c.inMat, hr)),
            ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
            ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              MvPolynomial.X (varCnj (pendingMat (w ++ [c])) (.inl u) (.inl v)) *
                MvPolynomial.X (varEntY g i) *
                openAccPoly P S pA ηA pB ηB r UV a i g j
                  (stepsList (w ++ [c])
                    (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp)))
                    (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))))
                  baseCfg a j u v
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hstep1 :
              (∑ rows ∈ validRowTuples κ w,
                ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
                    ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
                ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
                ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, ∑ mid : TC.Dat k,
                  rowFactorPoly m hr p₂ mid *
                    (MvPolynomial.X (varEntY g i) *
                      MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                        (openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂))) =
              ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
                ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
                ∑ rows ∈ validRowTuples κ w,
                ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
                    ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (c.inMat, hr)),
                ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
                ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                  MvPolynomial.X (varCnj (pendingMat (w ++ [c])) (.inl u) (.inl v)) *
                    MvPolynomial.X (varEntY g i) *
                    openAccPoly P S pA ηA pB ηB r UV a i g j
                      (stepsList (w ++ [c])
                        (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp)))
                        (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))))
                      baseCfg a j u v := by
            have hswap4 : ∀ {α₁ α₂ : Type}
                (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂)
                (f : TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → α₁ → α₂ →
                  MvPolynomial (HiddenVar k κ) ℂ),
                ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
                  ∑ x ∈ s₁, ∑ y ∈ s₂ x, f a i g j x y =
                ∑ x ∈ s₁, ∑ y ∈ s₂ x,
                  ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
                    f a i g j x y := fun s₁ s₂ f => by
              have h1 : ∀ {γ : Type} (s' : Finset γ)
                  (g : TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → γ →
                    MvPolynomial (HiddenVar k κ) ℂ),
                  ∑ a, ∑ i, ∑ g', ∑ j, ∑ x ∈ s', g a i g' j x =
                  ∑ x ∈ s', ∑ a, ∑ i, ∑ g', ∑ j, g a i g' j x := fun s' g => by
                conv_lhs => arg 2; ext a; arg 2; ext i; arg 2; ext g'; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext a; arg 2; ext i; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
              rw [h1 s₁]
              exact Finset.sum_congr rfl fun x _ => h1 (s₂ x) _
            have hswap2 : ∀ {α₁ α₂ β : Type} [AddCommMonoid β]
                (r₁ : Finset (Fin w.length → κ)) (r₂ : (Fin w.length → κ) → Finset κ)
                (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂)
                (f : (Fin w.length → κ) → κ → α₁ → α₂ → β),
                ∑ rows ∈ r₁, ∑ hr ∈ r₂ rows, ∑ x ∈ s₁, ∑ y ∈ s₂ x, f rows hr x y =
                ∑ x ∈ s₁, ∑ y ∈ s₂ x, ∑ rows ∈ r₁, ∑ hr ∈ r₂ rows, f rows hr x y :=
              fun r₁ r₂ s₁ s₂ f => by
              conv_lhs => arg 2; ext rows; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              conv_lhs => arg 2; ext rows; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            trans ∑ rows ∈ validRowTuples κ w,
                ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
                    ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
                ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
                ∑ s_new ∈ (openSlots P baseCfg c.box).filter (fun s_new => ∀ q : Fin w.length, s q ≠ s_new),
                ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
                ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                  MvPolynomial.X (varCnj (pendingMat (w ++ [c])) (.inl u) (.inl v)) *
                    MvPolynomial.X (varEntY g i) *
                    openAccPoly P S pA ηA pB ηB r UV a i g j
                      (stepsList (w ++ [c])
                        (fun q => Fin.snoc (α := fun _ => Fin P.L) s s_new (q.cast (by simp)))
                        (fun q => Fin.snoc (α := fun _ => κ) rows hr (q.cast (by simp))))
                      baseCfg a j u v
            · refine Finset.sum_congr rfl fun rows hrows => Finset.sum_congr rfl fun hr hhr => ?_
              simp_rw [hlhs_rw s hs rows hrows hr hhr]
              exact hswap4 _ _ _
            · rw [hswap2]
              refine Finset.sum_congr rfl fun c hc => ?_
              have hcm : c.inMat = m := (Finset.mem_filter.mp hc).2
              refine Finset.sum_congr rfl fun s_new _ => ?_
              simp only [hcm]
          exact hstep1
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [LAppSequencesAux.sum_validSlotTuples_snoc P baseCfg w c]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s_new _ => ?_
        rw [LAppSequencesAux.sum_validRowTuples_snoc w c]
    have hRHS_eq :
        (if m = .Y then
            ∫ t, evalHidden t (closedWordPolySum P κ S pA ηA pB ηB r UV baseCfg w)
              ∂TC.haarTriple (TC.Dat k) κ
          else 0) +
        ∑ c ∈ Finset.univ.filter (fun c : Change => c.inMat = m),
          ∫ t, evalHidden t (openWordPolySum P κ S pA ηA pB ηB r UV baseCfg (w ++ [c]))
            ∂TC.haarTriple (TC.Dat k) κ =
        ∫ t, evalHidden t (closePoly + extPoly) ∂TC.haarTriple (TC.Dat k) κ := by
      rw [show (fun t => evalHidden t (closePoly + extPoly)) =
          fun t => evalHidden t closePoly + evalHidden t extPoly from
        funext fun t => evalHidden_add t _ _,
        integral_add (hint_eval _) (hint_eval _)]
      congr 1
      · by_cases hmY : m = .Y <;> simp [closePoly, hmY]
      · simp only [extPoly, evalHidden_sum]
        rw [integral_finsetSum _ fun c _ => hint_eval _]
    have hcomb_eq : closePoly + extPoly =
        ∑ s ∈ validSlotTuples P baseCfg w, ∑ rows ∈ validRowTuples κ w,
          ∑ hr ∈ Finset.univ.filter (fun hr : κ =>
              ∀ q : Fin w.length, (w[q].inMat, rows q) ≠ (m, hr)),
          ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
          ∑ p₁ : TC.Dat k, ∑ p₂ : TC.Dat k, ∑ mid : TC.Dat k,
            rowFactorPoly m hr p₂ mid *
              MvPolynomial.pderiv (varEnt m (.inl p₁) (.inl mid))
                (MvPolynomial.X (varEntY g i) *
                  openAccPoly P S pA ηA pB ηB r UV a i g j (stepsList w s rows) baseCfg a j p₁ p₂) := by
      rw [← hclose_eq, ← hext_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun rows _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun hr _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun mid _ => ?_
      rw [← mul_add, ← MvPolynomial.pderiv_mul]
    have hpull_sum : ∀ {ι : Type} (S' : Finset ι) (f : ι → MvPolynomial (HiddenVar k κ) ℂ),
        ∫ t, evalHidden t (∑ x ∈ S', f x) ∂TC.haarTriple (TC.Dat k) κ =
          ∑ x ∈ S', ∫ t, evalHidden t (f x) ∂TC.haarTriple (TC.Dat k) κ := fun S' f => by
      conv_lhs => arg 2; ext t; rw [evalHidden_sum]
      exact integral_finsetSum _ fun x _ => hint_eval _
    rw [hRHS_eq, hcomb_eq, hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hpull_sum, hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rows hrows_mem => ?_
    rw [hpull_sum]
    conv_rhs =>
      arg 2; rw [hpull_sum]
      arg 2; ext hr; rw [hpull_sum]
      arg 2; ext a; rw [hpull_sum]
      arg 2; ext i; rw [hpull_sum]
      arg 2; ext g; rw [hpull_sum]
      arg 2; ext j; rw [hpull_sum]
      arg 2; ext p₁; rw [hpull_sum]
      arg 2; ext p₂; rw [hpull_sum]
    have hswap_hr : ∀ (S' : Finset κ)
        (F : κ → TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → ℂ),
        ∑ hr ∈ S', ∑ a, ∑ i, ∑ g, ∑ j, ∑ p₁, ∑ p₂, F hr a i g j p₁ p₂ =
        ∑ a, ∑ i, ∑ g, ∑ j, ∑ p₁, ∑ p₂, ∑ hr ∈ S', F hr a i g j p₁ p₂ := fun S' F => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      exact Finset.sum_comm
    conv_rhs => arg 2; rw [hswap_hr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [hpull_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [hK_step s hs rows hrows_mem a i g j p₁ p₂]
  rw [hopen_rw w, hstep_poly, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  congr 1
  · by_cases hmY : m = .Y
    · simp only [m, hmY, ↓reduceIte, hclosed_rw]
      rw [rowDenomClosed_eq]
      push_cast [invK, m, hmY]
      ring
    · have hmY' : pendingMat w ≠ .Y := hmY
      simp [hmY, hmY']
  · rw [Finset.mul_sum]
    have hnw : nextWords w = (Finset.univ.filter fun c : Change => c.inMat = m).image (fun c => w ++ [c]) := by
      ext w'
      rw [LAppSequencesAux.mem_nextWords_iff, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]
      exact ⟨fun ⟨c, h1, h2⟩ => ⟨c, h2, h1.symm⟩, fun ⟨c, h2, h1⟩ => ⟨c, h1.symm, h2⟩⟩
    rw [hnw, Finset.sum_image (fun c₁ _ c₂ _ h => by simpa using List.append_cancel_left h)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcm : c.inMat = m := (Finset.mem_filter.mp hc).2
    rw [hopen_rw (w ++ [c]), rowDenomOpen_concat, hcm]
    push_cast [invK]
    ring

end PolyBridge


/-! ### Exact sequence expansion (`score_expansion`) -/

section Expansion

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Exact sequence expansion at fixed terminal pairs `UV`** (used directly by the fixed-error
track `LAppFixedMiddle` at `UV = (1, 1)` and lifted by Fubini to `score_expansion`): for every
depth `L` with `(L + 1) / 2 ≤ |κ|`, the expected masked score equals the sum of closed sequences
of length `< L` plus the open remainder of length `L`. -/
theorem score_expansion_fixedUV (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ t, maskScore P S pA ηA pB ηB r baseCfg (t, UV) ∂TC.haarTriple (TC.Dat k) κ =
      (∑ w ∈ closedWords L, seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w) +
        seqRemainderFixedUV P κ S pA ηA pB ηB r UV baseCfg L := by
  induction L with
  | zero =>
    simp [closedWords_zero, seqRemainderFixedUV, validWords, openTermFixedUV_nil P S pA ηA pB ηB r UV hBase]
  | succ L ih =>
    rw [ih (by omega), seqRemainderFixedUV]
    have hstep : ∀ w ∈ validWords L,
        openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w =
          (if pendingMat w = .Y then seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w else 0) +
            ∑ w' ∈ nextWords w, openTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w' := by
      intro w hw
      obtain ⟨hv, hlen⟩ := mem_validWords.mp hw
      have hlt : usedCount w (pendingMat w) < Fintype.card κ :=
        lt_of_lt_of_le (usedCount_pendingMat_lt hv (by omega : w.length < L + 1)) hL
      exact openTermFixedUV_step P S hηA hηB UV hBase hv hlt
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← add_assoc]
    congr 1
    · rw [closedWords_succ, Finset.sum_union (disjoint_closedWords_closedWordsOfLen L)]
      congr 1
      rw [closedWordsOfLen, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => by simp
    · rw [seqRemainderFixedUV, validWords, Finset.sum_biUnion]
      intro u₁ _ u₂ _ hne
      change Disjoint (nextWords u₁) (nextWords u₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨c₁, h1, _⟩ := LAppSequencesAux.mem_nextWords_iff.mp hw₁
      obtain ⟨c₂, h2, _⟩ := LAppSequencesAux.mem_nextWords_iff.mp hw₂
      exact hne (by simpa using congrArg List.dropLast (h1.symm.trans h2))

/-- **Plan `score_expansion`**: exact expansion of the expected masked score over `LC.mu1 k κ`
into closed sequences of length `< L` plus the open remainder of length `L`. -/
theorem score_expansion (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ θ, maskScore P S pA ηA pB ηB r baseCfg θ ∂LC.mu1 k κ =
      (∑ w ∈ closedWords L, seqTerm P κ S pA ηA pB ηB r baseCfg w) +
        seqRemainder P κ S pA ηA pB ηB r baseCfg L := by
  have hint_closed : ∀ w : List Change,
      Integrable (fun uv =>
        ((seqScalarClosed ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
          ∫ t, closedTermInner P S pA ηA pB ηB r baseCfg w (t, uv) ∂TC.haarTriple (TC.Dat k) κ)
        ((LC.haarPair (TC.Dat k)).prod (LC.haarPair (TC.Dat k))) := fun w =>
    (LC.integrable_compact_of_continuous (LC.mu1 k κ)
      (continuous_closedTermInner P S pA ηA pB ηB r baseCfg w)).integral_prod_right.const_mul _
  have hint_open : ∀ w : List Change,
      Integrable (fun uv =>
        ((seqScalarOpen ηA ηB k (Fintype.card κ) w : ℝ) : ℂ) *
          ∫ t, openTermInner P S pA ηA pB ηB r baseCfg w (t, uv) ∂TC.haarTriple (TC.Dat k) κ)
        ((LC.haarPair (TC.Dat k)).prod (LC.haarPair (TC.Dat k))) := fun w =>
    (LC.integrable_compact_of_continuous (LC.mu1 k κ)
      (continuous_openTermInner P S pA ηA pB ηB r baseCfg w)).integral_prod_right.const_mul _
  rw [integral_mu1_eq_iterated (continuous_maskScore P S pA ηA pB ηB r baseCfg)]
  simp_rw [score_expansion_fixedUV P S hηA hηB _ hBase L hL, seqRemainderFixedUV,
    seqTermFixedUV, openTermFixedUV]
  rw [integral_add (integrable_finset_sum _ fun w _ => hint_closed w)
      (integrable_finset_sum _ fun w _ => hint_open w),
    integral_finsetSum _ fun w _ => hint_closed w,
    integral_finsetSum _ fun w _ => hint_open w]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul,
      ← integral_mu1_eq_iterated (continuous_closedTermInner P S pA ηA pB ηB r baseCfg w),
      seqTerm]
  · rw [seqRemainder]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul,
      ← integral_mu1_eq_iterated (continuous_openTermInner P S pA ηA pB ηB r baseCfg w),
      openTerm]

/-- Full-mask (`baseCfg = fun _ => .full`) expansion of `𝔼 psiScore` over `LC.mu1 k κ`. -/
theorem score_expansion_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ θ, psiScore P S pA ηA pB ηB r θ ∂LC.mu1 k κ =
      (∑ w ∈ closedWords L, seqTerm P κ S pA ηA pB ηB r (fun _ => .full) w) +
        seqRemainder P κ S pA ηA pB ηB r (fun _ => .full) L := by
  simpa only [maskScore_full] using
    score_expansion P S hηA hηB (validBaseCfg_full P) L hL

/-- Full-mask expansion at fixed `UV` (fixed error: `UV = (1, 1)`). -/
theorem score_expansion_fixedUV_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ t, psiScore P S pA ηA pB ηB r (t, UV) ∂TC.haarTriple (TC.Dat k) κ =
      (∑ w ∈ closedWords L, seqTermFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) w) +
        seqRemainderFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) L := by
  simpa only [maskScore_full] using
    score_expansion_fixedUV P S hηA hηB UV (validBaseCfg_full P) L hL

/-- Activation-string conditioned expansion (`unequal.tex` `[S4]`). -/
theorem score_expansion_act (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (A : Finset (Fin P.L)) (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ θ, maskScore P S pA ηA pB ηB r (actCfg P A) θ ∂LC.mu1 k κ =
      (∑ w ∈ closedWords L, seqTerm P κ S pA ηA pB ηB r (actCfg P A) w) +
        seqRemainder P κ S pA ηA pB ηB r (actCfg P A) L :=
  score_expansion P S hηA hηB (validBaseCfg_actCfg P A) L hL

/-- Splitting out the shortest closed sequence `[.fwdA, .revB]` (`3 ≤ L`) at fixed `UV`. -/
theorem score_expansion_split_fixedUV (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {L : ℕ} (hL3 : 3 ≤ L) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ t, maskScore P S pA ηA pB ηB r baseCfg (t, UV) ∂TC.haarTriple (TC.Dat k) κ =
      seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg [.fwdA, .revB] +
        (∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length),
          seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg w) +
        seqRemainderFixedUV P κ S pA ηA pB ηB r UV baseCfg L := by
  rw [score_expansion_fixedUV P S hηA hηB UV hBase L hL,
    sum_closedWords_eq_shortest_add hL3]

/-- Splitting out the shortest closed sequence `[.fwdA, .revB]` (`3 ≤ L`) over `LC.mu1 k κ`. -/
theorem score_expansion_split (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg)
    {L : ℕ} (hL3 : 3 ≤ L) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    ∫ θ, maskScore P S pA ηA pB ηB r baseCfg θ ∂LC.mu1 k κ =
      seqTerm P κ S pA ηA pB ηB r baseCfg [.fwdA, .revB] +
        (∑ w ∈ (closedWords L).filter (fun w => 4 ≤ w.length),
          seqTerm P κ S pA ηA pB ηB r baseCfg w) +
        seqRemainder P κ S pA ηA pB ηB r baseCfg L := by
  rw [score_expansion P S hηA hηB hBase L hL, sum_closedWords_eq_shortest_add hL3]

/-- Real-part form of `score_expansion_full`. -/
theorem re_score_expansion_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    (∫ θ, psiScore P S pA ηA pB ηB r θ ∂LC.mu1 k κ).re =
      (∑ w ∈ closedWords L, (seqTerm P κ S pA ηA pB ηB r (fun _ => .full) w).re) +
        (seqRemainder P κ S pA ηA pB ηB r (fun _ => .full) L).re := by
  rw [score_expansion_full P S hηA hηB L hL, Complex.add_re, Complex.re_sum]

/-- Real-part form of `score_expansion_fixedUV_full`. -/
theorem re_score_expansion_fixedUV_full (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hηA : ηA ∈ Set.Ico (0 : ℝ) 1) (hηB : ηB ∈ Set.Ico (0 : ℝ) 1)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    (L : ℕ) (hL : (L + 1) / 2 ≤ Fintype.card κ) :
    (∫ t, psiScore P S pA ηA pB ηB r (t, UV) ∂TC.haarTriple (TC.Dat k) κ).re =
      (∑ w ∈ closedWords L, (seqTermFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) w).re) +
        (seqRemainderFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) L).re := by
  rw [score_expansion_fixedUV_full P S hηA hηB UV L hL, Complex.add_re, Complex.re_sum]

end Expansion

/-! ### Shortest closed sequence (`[L5]`, eq. `(eq:shortest)`) -/

section Shortest

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **`[L5]`, eq. `(eq:shortest)` at fixed `UV` and general `ValidBaseCfg`**: the shortest closed
sequence `[.fwdA, .revB]` evaluates to
`h_A h_B (n / r_h)^3 𝔼 ∑_{s,t} ⟨Γ_{ts} (D_X)_R (D_Z)_{O_s} M ψ_first, Γ_{st} (D_Y)_R M ψ_second⟩`. -/
theorem seqTerm_shortest_fixedUV (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k))
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    seqTermFixedUV P κ S pA ηA pB ηB r UV baseCfg [.fwdA, .revB] =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ t, ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV))))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV))))
          ∂TC.haarTriple (TC.Dat k) κ := by
  have hpoint : ∀ t : TC.HiddenTriple (TC.Dat k) κ,
      closedTermInner P S pA ηA pB ηB r baseCfg [.fwdA, .revB] (t, UV) =
        (2 ^ k : ℂ) * ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV))))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV)))) := by
    intro t
    let lab : Fin 3 → HiddenMat := ![.X, .Z, .Y]
    have hlab_inj : Function.Injective lab := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [lab]
    let T : MultilinearMap ℂ (fun _ : Fin 3 => CMatrix (TC.Dat k)) ℂ :=
      ∑ s ∈ validSlotTuples P baseCfg [.fwdA, .revB],
        (LAppSequencesAux.closedIntegrandLin P S pA ηA pB ηB r baseCfg (t, UV)).compMultilinearMap
          (LAppSequencesAux.closedChainML P κ [.fwdA, .revB] s)
    have hrow : ∀ θ_row : HiddenMat × κ → ℝ,
        closedTermIntegrand P S pA ηA pB ηB r baseCfg [.fwdA, .revB] (t, UV) θ_row =
          T (fun q => rowFilter (TC.hiddenRows (hiddenMatOf t (lab q)))
            fun hr => θ_row (lab q, hr)) := by
      intro θ_row
      simp only [closedTermIntegrand, T, MultilinearMap.sum_apply,
        LinearMap.compMultilinearMap_apply, LAppSequencesAux.closedChainML_apply,
        rowFiltersOf, wordOpDistinct]
      rw [Matrix.mul_sum, LAppSequencesAux.rearrange_sum, LAppSequencesAux.liftFREnv_sum,
        Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine congrArg (LAppSequencesAux.closedIntegrandLin P S pA ηA pB ηB r baseCfg (t, UV)) ?_
      refine congrArg (auxFilter P k κ (rowFilter (TC.hiddenRows (hiddenMatOf t .Y))
        fun hr => θ_row (.Y, hr)) * ·) ?_
      refine congrArg (wordChainOp P k κ [.fwdA, .revB] s) (funext fun q => ?_)
      fin_cases q <;> rfl
    rw [closedTermInner]
    simp_rw [hrow]
    rw [integral_multilinear_rowFilter_of_injective lab hlab_inj
      (fun m => TC.hiddenRows (hiddenMatOf t m)) T]
    simp only [T, MultilinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
      LAppSequencesAux.closedChainML_apply, ← TC.defect_eq,
      LAppSequencesAux.closedIntegrandLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hdef_last : TC.defect (hiddenMatOf t (lab (Fin.last [Change.fwdA, Change.revB].length))) =
        TC.defect t.2.1 := rfl
    have hdef_init :
        Fin.init (fun q : Fin 3 => TC.defect (hiddenMatOf t (lab q))) =
          ![TC.defect t.1, TC.defect t.2.2] := by
      funext q; fin_cases q <;> rfl
    simp_rw [hdef_last, hdef_init]
    have hslots :
        ∑ s ∈ validSlotTuples P baseCfg [.fwdA, .revB],
          star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV)) ⬝ᵥ
            (liftFREnv P k κ (rearrange
              (auxFilter P k κ (TC.defect t.2.1) *
                wordChainOp P k κ [.fwdA, .revB] s
                  ![TC.defect t.1, TC.defect t.2.2])) *ᵥ
             (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV))) =
        ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
          star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV)) ⬝ᵥ
            (liftFREnv P k κ (rearrange
              (auxFilter P k κ (TC.defect t.2.1) *
                (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
                  (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1))))) *ᵥ
             (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV))) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij'
        (fun f _ => (f 0, f 1))
        (fun p _ => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        have h := (Finset.mem_filter.mp hf).2.2
        exact Finset.mem_product.mpr ⟨h 0, h 1⟩
      · rintro ⟨s, t'⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hs, ht'⟩
        have hst : s ≠ t' := ne_of_mem_slotSet_ne Bool.false_ne_true
          (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht').1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        · intro q; fin_cases q
          · exact hs
          · exact ht'
      · intro f _; funext q; fin_cases q <;> rfl
      · rintro ⟨s, t'⟩ _; rfl
      · intro f _
        simp only [wordChainOp, List.ofFn_succ, List.ofFn_zero, listProdRev, Matrix.one_mul]
        rfl
    have hpair : ∀ s ∈ openSlots P baseCfg false, ∀ t' ∈ openSlots P baseCfg true,
        star (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV)) ⬝ᵥ
          (liftFREnv P k κ (rearrange
            (auxFilter P k κ (TC.defect t.2.1) *
              (stepOp P k κ .revB t' * auxFilter P k κ (TC.defect t.2.2) *
                (stepOp P k κ .fwdA s * auxFilter P k κ (TC.defect t.1))))) *ᵥ
           (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV))) =
        (2 ^ k : ℂ) *
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV))))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV)))) := by
      intro s hs t' ht'
      have hsA : s ∈ slotsA P := (Finset.mem_filter.mp hs).1
      have htB : t' ∈ slotsB P := (Finset.mem_filter.mp ht').1
      have hst : s ≠ t' := ne_of_mem_slotSet_ne Bool.false_ne_true hsA htB
      have hQs := LAppSequencesAux.labOp_open_of_isOpen (κ := κ) (hBase s) (Finset.mem_filter.mp hs).2
      have hQt := LAppSequencesAux.labOp_open_of_isOpen (κ := κ) (hBase t') (Finset.mem_filter.mp ht').2
      have hbridge := shortest_pair_mask_eq_inner_Γ P S pA ηA pB ηB r (t, UV) hsA htB
        (fun r' => (baseCfg r').toLabOp κ) (LAppSequencesAux.validBaseCfg_toLabOp P hBase)
        hQs hQt (TC.defect_isHermitian t.1) (TC.defect_isHermitian t.2.2) (TC.defect t.2.1)
      have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
      let rhs : ℂ :=
        star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
            ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, UV))))) ⬝ᵥ
          (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
            (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, UV))))
      change _ = (2 ^ k : ℂ) * rhs
      rw [show (2 ^ k : ℂ) * rhs = ((2 ^ k : ℂ)⁻¹) ^ 2 * ((2 ^ k : ℂ) ^ 3 * rhs) by field_simp]
      have hbridge' := hbridge.symm
      rw [show (envProdOp P fun r' => SlotInsert.toLabOp κ (baseCfg r')) =
        basePsiMask P κ baseCfg from rfl] at hbridge'
      rw [hbridge', Finset.mul_sum]
      rw [liftFREnv_rearrange_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have haux_expand := LAppSequencesAux.auxBlock_shortest_pair P t s t' a i g j
      rw [haux_expand, LAppSequencesAux.liftEnv_smul, Matrix.mul_smul, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [LAppSequencesAux.liftEnv_sum, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum,
        LAppSequencesAux.liftEnv_smul, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ =>
        Finset.sum_congr rfl fun i' _ => ?_
      congr 1
      rw [LAppSequencesAux.masked_inner_eq_unmasked P hBase, baseEnvMask,
        show envMaskOp P (fun r' => (baseCfg r').toLabOp κ) *
          (envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) *
            envSlotOp P s (liftTagOp κ (fwdTagMat l v u a))) *
          envMaskOp P (fun r' => (baseCfg r').toLabOp κ) =
          envMaskOp P (Function.update (Function.update (fun r' => (baseCfg r').toLabOp κ) s
            (liftTagOp κ (fwdTagMat l v u a))) t' (liftTagOp κ (revTagMat v' g i' u))) by
          have h1 : envSlotOp P s (liftTagOp κ (fwdTagMat l v u a)) *
              envMaskOp P (fun r' => (baseCfg r').toLabOp κ) =
              envMaskOp P (Function.update (fun r' => (baseCfg r').toLabOp κ) s
                (liftTagOp κ (fwdTagMat l v u a))) := by
            rw [LAppSequencesAux.envSlotOp_mul_envMaskOp]
            congr 1; funext r'
            by_cases hr' : r' = s
            · subst hr'; simp [LAppSequencesAux.liftTagOp_mul_labOp hQs]
            · simp [Function.update_of_ne hr']
          have h2 : envSlotOp P t' (liftTagOp κ (revTagMat v' g i' u)) *
              envMaskOp P (Function.update (fun r' => (baseCfg r').toLabOp κ) s
                (liftTagOp κ (fwdTagMat l v u a))) =
              envMaskOp P (Function.update (Function.update (fun r' => (baseCfg r').toLabOp κ) s
                (liftTagOp κ (fwdTagMat l v u a))) t' (liftTagOp κ (revTagMat v' g i' u))) := by
            rw [LAppSequencesAux.envSlotOp_mul_envMaskOp]
            congr 1; funext r'
            by_cases hr' : r' = t'
            · subst hr'; simp [Function.update_of_ne hst.symm, LAppSequencesAux.liftTagOp_mul_labOp hQt]
            · simp [Function.update_of_ne hr']
          rw [Matrix.mul_assoc (envMaskOp P _), Matrix.mul_assoc (envSlotOp P t' _), h1, h2,
            LAppSequencesAux.envMaskOp_mul]
          congr 1; funext r'
          by_cases hr1 : r' = t'
          · subst hr1; simp [LAppSequencesAux.labOp_mul_liftTagOp hQt]
          · by_cases hr2 : r' = s
            · subst hr2; simp [Function.update_of_ne hr1, LAppSequencesAux.labOp_mul_liftTagOp hQs]
            · simp [Function.update_of_ne hr1, Function.update_of_ne hr2,
                LAppSequencesAux.labOp_mul_self_of_valid (LAppSequencesAux.validBaseCfg_toLabOp P hBase r')],
        liftEnv_envMaskOp, ← crossWith_eq_inner]
    rw [hslots, Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t' ht' => hpair s hs t' ht']
    simp_rw [← Finset.mul_sum]
  rw [seqTermFixedUV, seqScalarClosed_shortest]
  simp_rw [hpoint, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  push_cast
  have hr : Fintype.card κ = 0 ∨ Fintype.card κ ≠ 0 := eq_or_ne _ _
  rcases hr with hr | hr
  · simp [hr]
  · have hrc : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    field_simp

/-- **Plan `seqTerm_shortest`** (`[L5]`, eq. `(eq:shortest)` over `LC.mu1 k κ`, general
`ValidBaseCfg`). -/
theorem seqTerm_shortest (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    {baseCfg : Fin P.L → SlotInsert k} (hBase : ValidBaseCfg P baseCfg) :
    seqTerm P κ S pA ηA pB ηB r baseCfg [.fwdA, .revB] =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ θ, ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
                (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ)))
          ∂LC.mu1 k κ := by
  have hcont_rhs : Continuous fun θ : LC.Theta1 k κ =>
      ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
        star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
            ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
          (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
            (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true θ))) := by
    have hcont_mulVec : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
        {f : LC.Theta1 k κ → Matrix β α ℂ} {v : LC.Theta1 k κ → α → ℂ},
        Continuous f → Continuous v → Continuous fun θ => f θ *ᵥ v θ := fun hf hv =>
      continuous_pi fun i => by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).mul ((continuous_apply j).comp hv)
    have hcont_op1 : ∀ (a : TC.Addr P.L) {M : LC.Theta1 k κ → CMatrix (TC.Dat k)},
        Continuous M → Continuous fun θ => (psiRegs P k κ).op1 a (M θ) := fun a _ hM =>
      continuous_matrix fun ω ω' => by
        change Continuous fun θ => (psiRegs P k κ).op1 a _ ω ω'
        simp only [TC.Regs.op1_apply]
        cases ((psiRegs P k κ).lens a).link ω ω' with
        | none => exact continuous_const
        | some p => exact hM.matrix_elem p.1 p.2
    have hX : Continuous fun θ : LC.Theta1 k κ => TC.defect θ.Xh :=
      TC.continuous_defect.comp ((continuous_hiddenMatOf .X).comp continuous_fst)
    have hY : Continuous fun θ : LC.Theta1 k κ => TC.defect θ.Yh :=
      TC.continuous_defect.comp ((continuous_hiddenMatOf .Y).comp continuous_fst)
    have hZ : Continuous fun θ : LC.Theta1 k κ => TC.defect θ.Zh :=
      TC.continuous_defect.comp ((continuous_hiddenMatOf .Z).comp continuous_fst)
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t' _ => ?_
    have hv1 := (hcont_mulVec (f := fun _ => Γ P k κ t' s) continuous_const
      (hcont_mulVec (hcont_op1 .ref hX)
        (hcont_mulVec (hcont_op1 (Oreg s) hZ)
          (hcont_mulVec (f := fun _ => basePsiMask P κ baseCfg) continuous_const
            (continuous_ψ P S pA ηA pB ηB r false))))).star
    have hv2 := hcont_mulVec (f := fun _ => Γ P k κ s t') continuous_const
      (hcont_mulVec (hcont_op1 .ref hY)
        (hcont_mulVec (f := fun _ => basePsiMask P κ baseCfg) continuous_const
          (continuous_ψ P S pA ηA pB ηB r true)))
    exact continuous_finsetSum _ fun ω _ =>
      ((continuous_apply ω).comp hv1).mul ((continuous_apply ω).comp hv2)
  rw [seqTerm, integral_mu1_eq_iterated (continuous_closedTermInner P S pA ηA pB ηB r baseCfg [.fwdA, .revB]),
    ← integral_const_mul]
  have hstep : ∀ uv,
      ((seqScalarClosed ηA ηB k (Fintype.card κ) [.fwdA, .revB] : ℝ) : ℂ) *
        ∫ t, closedTermInner P S pA ηA pB ηB r baseCfg [.fwdA, .revB] (t, uv)
          ∂TC.haarTriple (TC.Dat k) κ =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ t, ∑ s ∈ openSlots P baseCfg false, ∑ t' ∈ openSlots P baseCfg true,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r false (t, uv))))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              (basePsiMask P κ baseCfg *ᵥ ψ P S pA ηA pB ηB r true (t, uv))))
          ∂TC.haarTriple (TC.Dat k) κ :=
    fun uv => seqTerm_shortest_fixedUV P S pA ηA pB ηB r uv hBase
  simp_rw [hstep, integral_const_mul]
  congr 1
  exact (integral_mu1_eq_iterated hcont_rhs).symm

/-- Shortest closed sequence for the full cross block (`baseCfg = fun _ => .full`, over `LC.mu1`). -/
theorem seqTerm_shortest_full (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    seqTerm P κ S pA ηA pB ηB r (fun _ => .full) [.fwdA, .revB] =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ θ, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
                ψ P S pA ηA pB ηB r false θ))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
              ψ P S pA ηA pB ηB r true θ))
          ∂LC.mu1 k κ := by
  simpa only [openSlots_full, basePsiMask_full_mulVec_ψ] using
    seqTerm_shortest P S pA ηA pB ηB r (validBaseCfg_full P)

/-- Shortest closed sequence for the full cross block at fixed `UV` (fixed error: `UV = (1, 1)`). -/
theorem seqTerm_shortest_fixedUV_full (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) :
    seqTermFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) [.fwdA, .revB] =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                ψ P S pA ηA pB ηB r false (t, UV)))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              ψ P S pA ηA pB ηB r true (t, UV)))
          ∂TC.haarTriple (TC.Dat k) κ := by
  simpa only [openSlots_full, basePsiMask_full_mulVec_ψ] using
    seqTerm_shortest_fixedUV P S pA ηA pB ηB r UV (validBaseCfg_full P)

/-- Shortest closed sequence on an activation string `A ⊆ slotsB P` (`unequal.tex` `[S4]`). -/
theorem seqTerm_shortest_act (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (A : Finset (Fin P.L)) :
    seqTerm P κ S pA ηA pB ηB r (actCfg P A) [.fwdA, .revB] =
      ((changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 : ℝ) : ℂ) *
        ∫ θ, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P ∩ A,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
                (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
              (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r true θ)))
          ∂LC.mu1 k κ := by
  simpa only [openSlots_actCfg_A, openSlots_actCfg_B, basePsiMask_actCfg] using
    seqTerm_shortest P S pA ηA pB ηB r (validBaseCfg_actCfg P A)

/-- Real-part form of `seqTerm_shortest_full` (eq. `(eq:shortest)`). -/
theorem re_seqTerm_shortest_full (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) :
    (seqTerm P κ S pA ηA pB ηB r (fun _ => .full) [.fwdA, .revB]).re =
      changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 *
        (∫ θ, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
                ψ P S pA ηA pB ηB r false θ))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
              ψ P S pA ηA pB ηB r true θ))
          ∂LC.mu1 k κ).re := by
  rw [seqTerm_shortest_full, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Real-part form of `seqTerm_shortest_fixedUV_full` (fixed error: `UV = (1, 1)`). -/
theorem re_seqTerm_shortest_fixedUV_full (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (UV : LC.Pair (TC.Dat k) × LC.Pair (TC.Dat k)) :
    (seqTermFixedUV P κ S pA ηA pB ηB r UV (fun _ => .full) [.fwdA, .revB]).re =
      changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 *
        (∫ t, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.1) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect t.2.2) *ᵥ
                ψ P S pA ηA pB ηB r false (t, UV)))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect t.2.1) *ᵥ
              ψ P S pA ηA pB ηB r true (t, UV)))
          ∂TC.haarTriple (TC.Dat k) κ).re := by
  rw [seqTerm_shortest_fixedUV_full, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Real-part form of `seqTerm_shortest_act` (`unequal.tex` `[S4]`). -/
theorem re_seqTerm_shortest_act (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (A : Finset (Fin P.L)) :
    (seqTerm P κ S pA ηA pB ηB r (actCfg P A) [.fwdA, .revB]).re =
      changeScale ηA * changeScale ηB * ((2 ^ k : ℝ) / Fintype.card κ) ^ 3 *
        (∫ θ, ∑ s ∈ slotsA P, ∑ t' ∈ slotsB P ∩ A,
          star (Γ P k κ t' s *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Xh) *ᵥ
              ((psiRegs P k κ).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
                (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r false θ)))) ⬝ᵥ
            (Γ P k κ s t' *ᵥ ((psiRegs P k κ).op1 .ref (TC.defect θ.Yh) *ᵥ
              (actProj P k κ A *ᵥ ψ P S pA ηA pB ηB r true θ)))
          ∂LC.mu1 k κ).re := by
  rw [seqTerm_shortest_act, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

end Shortest

end

end Indefinite.LApp
