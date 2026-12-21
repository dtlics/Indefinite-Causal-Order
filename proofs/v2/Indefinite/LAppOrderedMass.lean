import Indefinite.LAppOrderedMassA

/-!
# Low-range squared norms `W_π` and ordered mass (`LAppOrderedMass`)

Tier C module `LAppOrderedMass` (row `LAppOrderedMass` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppOrderedMassA` (constants `CW_raw`, `CW`, `c0Ord`,
`c2Ord`, `nOrd`, arithmetic helpers, the joint outward site family `envJointSites` /
`midJointSectorProj`, weighted `[L9]` tails `joint_row_tail_weighted`,
`normSq_one_sub_jointSector_ψ_le`, `normSq_one_sub_freshCSector_ψ_le`, and contraction/commutation
lemmas for `braFO`, `braPair`, `midCenterOp` and `Γ`) is imported and re-exported; consumers
(`LAppWeightsDef`, `LAppRetained`, `LAppFixedWeights`) import this file only.

**Paper.**  Appendix C (`sections/locations.tex`), subsection `app:sequences` (lines 273–285,
`eq:orderedmass`), and Appendix F (`sections/unequal.tex`, lines 66–79):
* `[L11]` (squared norms): fixing the return slot `s`, moving any middle filter `E` across its
  Bell bra to `I_s` by transposition (`move_E_across_bell`), applying `eq:portbound` to the joint
  outward list on `MidCfg` with `eq:jointrow`, and summing over the return list via `eq:portbound`
  and `eq:rows` yields `W_π = 𝔼 ∑_{s,t} ‖Γ_{st} D_R E_{O_t} ψ_π‖² ≤ C_W π_{last(π)}` for all
  contractions `D, E`.
* Abstract Cauchy–Schwarz and chronology selection (`ordered_mass_of_overlap`, shared with the
  fixed-error claim `[X2b]` in `LAppFixedWeights`, TD-35): an overlap
  `a ≤ Re 𝔼 ∑_{s,t} ⟨X_{st}, Y_{st}⟩` with total squared norms `≤ C₁` and `≤ C₂` splits by `ord`
  to force either `a² / (4 C₂) ≤ 𝔼 ∑_{¬ ord} ‖X_{st}‖²` or `a² / (4 C₁) ≤ 𝔼 ∑_{ord} ‖Y_{st}‖²`.
* `[L12]` (ordered mass, `eq:orderedmass`): combining `LCScore.circuit_score_low_of_error`,
  `LAppLongTerms.re_seqTerm_shortest_ge_full`, `LAppSequences.re_seqTerm_shortest_full`, `W_le` on
  both sides and `ordered_mass_of_overlap` yields an order `π` (no relabeling of `P` needed:
  `π = true` has `A` returning and `(D_Y, 1)`; `π = false` has `B` returning and `(D_X, D_Z)`) with
  `c₂ π_{last(π)} ≤ 𝔼 ∑_{s < t} ‖Γ_{st} D_R E_{O_t} ψ_π‖²`.

**Plan.**  Tier C outline Part 5.7 (row `LAppOrderedMass`: imports `LAppLongTerms`,
`LAppExceptional`, `LAppTestsLow`, `LCScore`; consumers `LAppWeightsDef`, `LAppRetained`), Part 5.9
(TD-35: `ordered_mass_of_overlap` shared with `LAppFixedWeights`), Part 3.2 (split rule), R5, R21;
lower-bound appendix outline §1.B `[L11]`, `[L12]`, §1.C `[X2b]`, §2.B `[L11]`, `[L12]`, §2.C `[X2b]`,
§5.3 entry `LAppOrderedMass` (`W_le`, `ordered_mass_of_overlap`, `ordered_mass`).

## Contents

* **`PortBound` sum bounds** (also consumed by `LAppRetained` `[L20]`(3)):
  * `sum_normSq_braFO_sector_le`, `sum_normSq_braPair_sector_le`;
  * `sum_normSq_braFO_le`, `sum_normSq_braFO_le_pi` (`∑_s ‖Q_s ψ_π‖² ≤ C π_{last(π)}`).
* **Squared-norm bounds (`[L11]`):** `W_le_raw`, **`W_le`**, `W_le_of_errLE`.
* **Ordered mass (`[L12]` and shared `[X2b]` helper):** **`ordered_mass_of_overlap`**,
  **`ordered_mass`**, `ordered_mass_of_errLE`.

## Proof routes

* `sum_normSq_braFO_sector_le`: decompose `v` over the subset `U ⊆ sites` of `C`-tagged slots;
  for fixed `s`, distinct `U` with `s ∈ U` map via `braFO s` to disjoint regions of `MidCfg`
  (`U = {j ∈ sites | isSlotTagC P j (ω'.2.2 j)} ∪ {s}`).  On each slice `U`, `(braFO s)ᴴ` agrees
  with `insertVE U (TC.Dat k) E_U` (with `u_j` for `j ∈ U` and the remaining env in `E_U`) and the
  sector projection agrees with `fullSectorE U (TC.Dat k) E_U false a`; apply
  `PortBoundAt.norm_conjTranspose_sq_le` and sum over `U ∈ sites.powerset`.
* `sum_normSq_braPair_sector_le`: identical slice decomposition over `U ⊆ sites` of `P`-tagged
  slots, with letters `TC.Dat k × TC.Dat k` (`Fintype.card = 4 ^ k`), center `(R, I_s)`, and
  `((√(2^k))⁻¹)^2 = (√(4^k))⁻¹`.
* `sum_normSq_braFO_le`: split `v = G_C *ᵥ v + (1 - G_C) *ᵥ v`, use `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`,
  apply `sum_normSq_braFO_sector_le` (with `1 + Cr = 33`, `2 * 33 = 66`), `normSq_braFO_mulVec_le`,
  `normSq_one_sub_freshCSector_ψ_le` and `card_slotSet_le_pow4`.
* `W_le_raw`: rewrite `Γ s t * op1 .ref D * op1 (Oreg t) E = braPair t * midCenterOp D Eᵀ * braFO s`
  using `braPair_mul_braFO`, `move_E_across_bell`, `braFO_mul_op1_ref_slotIn` and commutation of
  `.ref` with `Oreg t`/`Ireg s`.  Split `v = G_P *ᵥ v + (1 - G_P) *ᵥ v`, push `G_P` across
  `braFO s` (`braFO_mul_liftEnv_joint`, using `ne_of_mem_slotSet_ne`) and `midCenterOp`
  (`midCenterOp_commute_midJointSectorProj`), use `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`, bound the typical
  term by `sum_normSq_braPair_sector_le`, `normSq_midCenterOp_mulVec_le` (`‖Eᵀ‖ = ‖E‖ ≤ 1`),
  `one_add_jointRow_effMB_div_le` and `sum_normSq_braFO_le`, and bound the atypical term by
  `normSq_braPair_mulVec_le`, `normSq_midCenterOp_mulVec_le`, `normSq_braFO_mulVec_le`,
  `normSq_one_sub_jointSector_ψ_le` and `card_slotSet_le_pow4`.
* `W_le`: if the integrand is not `Integrable`, its Bochner integral is `0 ≤ CW * LP.pi _`;
  otherwise integrate `W_le_raw` via `MeasureTheory.integral_mono`, `ord_path0_mass_le`, `hε_le`
  and `tail_atypical_le_δ` with `LP.δ_div_N_le_pi` (`2 * 6600 + 1 = 13201 = CW`).
* `ordered_mass_of_overlap`: split the inner sum by `if ord s t`, take `re` inside `∫`
  (`integral_add`, `integral_finset_sum`, `Complex.reCLM.integral_comp_comm`), apply pointwise
  Cauchy–Schwarz `(star x ⬝ᵥ y).re ≤ √(∑ ‖x‖²) * √(∑ ‖y‖²)`, then integral Cauchy–Schwarz (via
  `√(f g) ≤ (r f + r⁻¹ g) / 2` optimised over `r > 0`) to get `a ≤ √(W₁ * C₂) + √(C₁ * W₂)`.  Thus
  either `a / 2 ≤ √(W₁ * C₂)` or `a / 2 ≤ √(C₁ * W₂)`; square and divide by `C₂` resp. `C₁`.
* `ordered_mass`: combine `re_integral_psiScore_ge`, `re_seqTerm_shortest_ge_full` (discharging
  `hγ`, `hn`, `hε_min` via `Cs_mul_γ_le_half_of_sq`, `nLong_le_nOrd`, `score_le_min_pi`, and
  `hψ_first`/`hψ_second` via `ord_path0_mass_le`), `inv_pow20_le_score_div_64` and
  `re_seqTerm_shortest_full` with `changeScale_le_two_mul` to get overlap `≥ √(π_β π_c) / 64`;
  apply `ordered_mass_of_overlap` with `S₁ = slotsA P`, `S₂ = slotsB P`, `ord s t := s < t`,
  `C₁ = CW * LP.pi LP.c`, `C₂ = CW * LP.pi LP.β`, using `W_le` (with `TC.norm_defect_le`,
  `‖(1 : CMatrix (TC.Dat k))‖ ≤ 1`, `Γ_mul_op1_slotOut_one`) and `Finset.sum_comm` plus
  `ne_of_mem_slotSet_ne` in the `π = false` branch.

Private helpers go in the namespace `Indefinite.LApp.LAppOrderedMassAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### `PortBound` sum bounds over return and outward lists -/

section PortSums

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LAppOrderedMassAux

private theorem isSlotTagC_eq_true_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (j : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    isSlotTagC P j o = true ↔ ∃ u a : TC.Dat k, o = some (slotLab P j (.tagC u a)) := by
  cases hpat : P.pattern j <;> cases o with
  | none => simp [isSlotTagC, hpat]
  | some l =>
    cases l with
    | inl l₁ => cases l₁ <;> simp [isSlotTagC, isTagCLab, slotLab, hpat]
    | inr l₂ => cases l₂ <;> simp [isSlotTagC, isTagCLab, slotLab, hpat]

private theorem isSlotTagP_eq_true_iff {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (j : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    isSlotTagP P j o = true ↔ ∃ i u : TC.Dat k, o = some (slotLab P j (.tagP i u)) := by
  cases hpat : P.pattern j <;> cases o with
  | none => simp [isSlotTagP, hpat]
  | some l =>
    cases l with
    | inl l₁ => cases l₁ <;> simp [isSlotTagP, isTagPLab, slotLab, hpat]
    | inr l₂ => cases l₂ <;> simp [isSlotTagP, isTagPLab, slotLab, hpat]

private theorem slotLab_tagC_inj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (j : Fin P.L) {u₁ a₁ u₂ a₂ : TC.Dat k}
    (h : slotLab (κ := κ) P j (.tagC u₁ a₁) = slotLab P j (.tagC u₂ a₂)) :
    u₁ = u₂ ∧ a₁ = a₂ := by
  cases hpat : P.pattern j <;> simp [slotLab, hpat] at h <;> exact h

private theorem slotLab_tagP_inj {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type}
    (j : Fin P.L) {i₁ u₁ i₂ u₂ : TC.Dat k}
    (h : slotLab (κ := κ) P j (.tagP i₁ u₁) = slotLab P j (.tagP i₂ u₂)) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  cases hpat : P.pattern j <;> simp [slotLab, hpat] at h <;> exact h

private theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem normSq_hermIdem_mulVec_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : CMatrix α} (hGh : G.IsHermitian) (hGp : G * G = G) (v : α → ℂ) :
    ∑ i : α, ‖(G *ᵥ v) i‖ ^ 2 ≤ ∑ i : α, ‖v i‖ ^ 2 := by
  let x : EuclideanSpace ℂ α := WithLp.toLp 2 v
  let y : EuclideanSpace ℂ α := G.toEuclideanLin x
  have h1 : ‖y‖ ^ 2 = (inner ℂ x y).re := by
    have hc : inner ℂ y y = inner ℂ x y := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (G *ᵥ x.ofLp) ⬝ᵥ star (G *ᵥ x.ofLp) = (G *ᵥ x.ofLp) ⬝ᵥ star x.ofLp
      rw [Matrix.star_mulVec, hGh.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hGp, dotProduct_comm]
    have := congrArg Complex.re hc
    rw [inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  have h2 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    rw [h1]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hle : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg x]
  simpa only [x, y, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hle

private theorem liftEnv_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {G : CMatrix (LowEnv P k κ)} (hG : G.IsHermitian) :
    (liftEnv P k κ G).IsHermitian := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    exact congrFun (congrFun hG.eq ω'.2.2) ω.2.2
  · have h' : ¬ (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h, h']

private theorem envFreshC_lens_get_tagC {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (u a : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagC u a))) :
    ((envFreshSites P k κ true).lens j).get e = some a := by
  cases hpat : P.pattern j <;>
    simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagCOutLens, slotLab, hpat, he]

private theorem envFreshC_lens_set_tagC {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (u a a' : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagC u a))) :
    ((envFreshSites P k κ true).lens j).set e a' =
      Function.update e j (some (slotLab P j (.tagC u a'))) := by
  cases hpat : P.pattern j <;>
    simp [envFreshSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagCOutLens, slotLab, hpat, he]

private theorem envJoint_lens_get_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (i u : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagP i u))) :
    ((envJointSites P k κ).lens j).get e = some (i, u) := by
  cases hpat : P.pattern j <;>
    simp [envJointSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagPJointLens, TC.Lens.pair, tagPInLens, tagPOutLens, slotLab, hpat, he]

private theorem envJoint_lens_set_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (i u i' u' : TC.Dat k) (e : LowEnv P k κ)
    (he : e j = some (slotLab P j (.tagP i u))) :
    ((envJointSites P k κ).lens j).set e (i', u') =
      Function.update e j (some (slotLab P j (.tagP i' u'))) := by
  cases hpat : P.pattern j <;>
    simp [envJointSites, TC.Lens.pi, TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty,
      tagPJointLens, TC.Lens.pair, tagPInLens, tagPOutLens, slotLab, hpat, he]

private theorem envSites_sectorProj_preserves_tag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Type} [Fintype V] [DecidableEq V]
    (F : SiteFamily (LowEnv P k κ) (Fin P.L) V)
    (tag : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Bool)
    (hpres : ∀ (j : Fin P.L) (e : LowEnv P k κ) (v : V),
      ∀ i : Fin P.L, tag i (((F.lens j).set e v) i) = tag i (e i))
    (sites : Finset (Fin P.L)) (a : ℕ) (U : Finset (Fin P.L)) :
    let d : LowEnv P k κ → Prop := fun e => ∀ j ∈ sites, tag j (e j) = true ↔ j ∈ U
    let _ : DecidablePred d := inferInstance
    Commute (F.sectorProj false a sites) (Matrix.diagonal fun e => if d e then (1 : ℂ) else 0) := by
  intro d _
  have hwrite : ∀ (T : Finset (Fin P.L)) (g : T → V) (e : LowEnv P k κ) (i : Fin P.L),
      tag i ((F.writeOn T g e) i) = tag i (e i) := by
    intro T g e i
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        tag i ((l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) i) = tag i (e i) from
      h T.attach.toList
    intro l
    induction l with
    | nil => rfl
    | cons q tl ih => simp only [List.foldr_cons]; rw [hpres, ih]
  have hN : Commute (F.Nsym false (a + 1) sites)
      (Matrix.diagonal fun e => if d e then (1 : ℂ) else 0) := by
    change F.Nsym false (a + 1) sites * _ = _ * F.Nsym false (a + 1) sites
    ext e₁ e₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hde : d e₁ ↔ d e₂
    · by_cases h1 : d e₁
      · rw [if_pos h1, if_pos (hde.mp h1), mul_one, one_mul]
      · rw [if_neg h1, if_neg (mt hde.mpr h1), mul_zero, zero_mul]
    · suffices h0 : F.Nsym false (a + 1) sites e₁ e₂ = 0 by simp [h0]
      rw [SiteFamily.Nsym_def, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [SiteFamily.symProjAt, TC.Lens.op_apply]
      cases hlk : (F.lensOn T).link e₁ e₂ with
      | none => rfl
      | some p =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hlk
        have htag : ∀ i : Fin P.L, tag i (e₂ i) = tag i (e₁ i) := by
          intro i
          rw [← hset, SiteFamily.lensOn]
          dsimp only
          split_ifs
          · exact hwrite T p.2 e₁ i
          · rfl
        exact absurd (forall_congr' fun j => imp_congr_right fun _ => by rw [htag j]) hde
  exact nullProj_commute hN

private theorem envFreshC_preserves_tagC {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k) (i : Fin P.L) :
    isSlotTagC P i ((((envFreshSites P k κ true).lens j).set e v) i) = isSlotTagC P i (e i) := by
  by_cases hij : i = j
  · subst hij
    change isSlotTagC P i (Function.update e i
      ((slotTagLens P tagCOutLens i).option.set (e i) v) i) = isSlotTagC P i (e i)
    rw [Function.update_self]
    cases hpat : P.pattern i <;> cases he : e i with
    | none => rfl
    | some l =>
      cases l with
      | inl l₁ => cases l₁ <;>
          simp [TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty, tagCOutLens,
            isSlotTagC, isTagCLab, hpat]
      | inr l₂ => cases l₂ <;>
          simp [TC.Lens.option, slotTagLens, TC.Lens.sum, TC.Lens.empty, tagCOutLens,
            isSlotTagC, isTagCLab, hpat]
  · simp [envFreshSites, TC.Lens.pi, Function.update_of_ne hij]

private theorem isTagPLab_tagPJointLens_set {k : ℕ} {κ : Type}
    (l : LC.Lab1 k κ) (v : TC.Dat k × TC.Dat k) :
    isTagPLab (tagPJointLens.set l v) = isTagPLab l := by
  cases l <;> rfl

private theorem envJoint_preserves_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k × TC.Dat k) (i : Fin P.L) :
    isSlotTagP P i ((((envJointSites P k κ).lens j).set e v) i) = isSlotTagP P i (e i) := by
  by_cases hij : i = j
  · subst hij
    change isSlotTagP P i (Function.update e i
      ((slotTagLens P tagPJointLens i).option.set (e i) v) i) = isSlotTagP P i (e i)
    rw [Function.update_self]
    cases he : e i with
    | none => cases P.pattern i <;> rfl
    | some l =>
      cases l with
      | inl l₁ =>
        cases hp : P.pattern i
        · simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum, isSlotTagP, Option.map_some]
          rw [if_neg Bool.false_ne_true]
          exact isTagPLab_tagPJointLens_set l₁ v
        · simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum, isSlotTagP,
            Option.map_some, ↓reduceIte, Sum.map_inl]
      | inr l₂ =>
        cases hp : P.pattern i
        · simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum, isSlotTagP, Option.map_some]
          rw [if_neg Bool.false_ne_true]
          rfl
        · simp only [TC.Lens.option, slotTagLens, hp, TC.Lens.sum, isSlotTagP,
            Option.map_some, ↓reduceIte, Sum.map_inr]
          exact isTagPLab_tagPJointLens_set l₂ v
  · simp [envJointSites, TC.Lens.pi, Function.update_of_ne hij]

private theorem symProjAt_pullback_of_embed {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {V : Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
    (F : SiteFamily (LowEnv P k κ) (Fin P.L) V)
    (U : Finset (Fin P.L)) (mkEnv : (U → V) → E → LowEnv P k κ)
    (hget : ∀ f e (j : U), (F.lens j.1).get (mkEnv f e) = some (f j))
    (hset : ∀ f e (j : U) (v : V), (F.lens j.1).set (mkEnv f e) v = mkEnv (Function.update f j v) e)
    (hfull_get_inj : ∀ f₁ f₂ e, mkEnv f₁ e = mkEnv f₂ e → f₁ = f₂)
    (T : Finset U) (p : FullIdx U V) (e : E) (w : LowEnv P k κ → ℂ) :
    let T' : Finset (Fin P.L) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    ((fullSitesE U V E).symProjAt false T *ᵥ
        fun q : FullIdx U V × E => w (mkEnv q.1.2 q.2)) (p, e) =
      (F.symProjAt false T' *ᵥ w) (mkEnv p.2 e) := by
  intro T'
  have hmemU : ∀ i : T', i.1 ∈ U := fun i => by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp i.2; exact hu ▸ u.2
  have hmemT : ∀ i : T', (⟨i.1, hmemU i⟩ : U) ∈ T := fun i => by
    obtain ⟨u, huT, hu⟩ := Finset.mem_map.mp i.2
    have : (⟨i.1, hmemU i⟩ : U) = u := Subtype.ext hu.symm
    exact this ▸ huT
  let eTT' : T ≃ T' :=
    { toFun := fun q => ⟨q.1.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
      invFun := fun i => ⟨⟨i.1, hmemU i⟩, hmemT i⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hfold_mk : ∀ (l : List T') (g' : T' → V) (f₀ : U → V), l.Nodup →
      l.foldr (fun (i : T') env => (F.lens i.1).set env (g' i)) (mkEnv f₀ e) =
        mkEnv (fun j : U => if hj : ∃ i ∈ l, i.1 = j.1 then g' hj.choose else f₀ j) e := by
    intro l g' f₀ hnd
    induction l with
    | nil => simp
    | cons i tl ih =>
      obtain ⟨hi, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, ih htl]
      rw [show (F.lens i.1).set _ (g' i) =
          (F.lens (⟨i.1, hmemU i⟩ : U).1).set _ (g' i) from rfl, hset]
      congr 1; funext j
      by_cases hji : j = ⟨i.1, hmemU i⟩
      · subst hji
        have hex : ∃ r ∈ i :: tl, r.1 = i.1 := ⟨i, List.mem_cons_self, rfl⟩
        rw [Function.update_self, dif_pos hex]
        obtain ⟨hr, hreq⟩ := hex.choose_spec
        have : hex.choose = i := by
          rcases List.mem_cons.mp hr with h1 | h1
          · exact h1
          · exact absurd ((Subtype.ext hreq.symm : i = hex.choose) ▸ h1) hi
        rw [this]
      · have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        rw [Function.update_of_ne hji]
        by_cases h2 : ∃ r ∈ tl, r.1 = j.1
        · have h1 : ∃ r ∈ i :: tl, r.1 = j.1 :=
            ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec.1, h2.choose_spec.2⟩
          rw [dif_pos h2, dif_pos h1]
          congr 1
          rcases List.mem_cons.mp h1.choose_spec.1 with ha | ha
          · exact absurd (by rw [← h1.choose_spec.2, ha]) hne
          · exact Subtype.ext (h2.choose_spec.2.trans h1.choose_spec.2.symm)
        · rw [dif_neg h2, dif_neg]
          rintro ⟨r, hr, hreq⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hne hreq
          · exact h2 ⟨r, hr', hreq⟩
  have hwrite_F : ∀ (f₀ : U → V) (g' : T' → V),
      F.writeOn T' g' (mkEnv f₀ e) =
        mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else f₀ j) e := by
    intro f₀ g'
    unfold SiteFamily.writeOn
    rw [hfold_mk T'.attach.toList g' f₀ (Finset.nodup_toList _)]
    congr 1; funext j
    by_cases hj : j ∈ T
    · have hex : ∃ i ∈ T'.attach.toList, i.1 = j.1 :=
        ⟨eTT' ⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      rw [dif_pos hex, dif_pos hj]
      congr 1
      exact Subtype.ext hex.choose_spec.2
    · rw [dif_neg hj, dif_neg]
      rintro ⟨i, _, hi⟩
      exact hj ((show (⟨i.1, hmemU i⟩ : U) = j from Subtype.ext hi) ▸ hmemT i)
  have hfold_full : ∀ (l : List T) (g : T → V) (f₀ : U → V), l.Nodup →
      l.foldr (fun (q : T) x => ((fullSitesE U V E).lens q.1).set x (g q)) ((p.1, f₀), e) =
        ((p.1, fun j : U => if hj : ∃ q ∈ l, q.1 = j then g hj.choose else f₀ j), e) := by
    intro l g f₀ hnd
    induction l with
    | nil => simp
    | cons q tl ih =>
      obtain ⟨hq, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, ih htl]
      have hupd : ((fullSitesE U V E).lens q.1).set
          ((p.1, fun j : U => if hj : ∃ r ∈ tl, r.1 = j then g hj.choose else f₀ j), e) (g q) =
          ((p.1, Function.update
            (fun j : U => if hj : ∃ r ∈ tl, r.1 = j then g hj.choose else f₀ j) q.1 (g q)), e) := rfl
      rw [hupd]
      congr 1; congr 1; funext j
      by_cases hjq : j = q.1
      · subst hjq
        have hex : ∃ r ∈ q :: tl, r.1 = q.1 := ⟨q, List.mem_cons_self, rfl⟩
        rw [Function.update_self, dif_pos hex]
        obtain ⟨hr, hreq⟩ := hex.choose_spec
        have : hex.choose = q := by
          rcases List.mem_cons.mp hr with h1 | h1
          · exact h1
          · exact absurd ((Subtype.ext hreq.symm : q = hex.choose) ▸ h1) hq
        rw [this]
      · rw [Function.update_of_ne hjq]
        by_cases h2 : ∃ r ∈ tl, r.1 = j
        · have h1 : ∃ r ∈ q :: tl, r.1 = j :=
            ⟨h2.choose, List.mem_cons_of_mem _ h2.choose_spec.1, h2.choose_spec.2⟩
          rw [dif_pos h2, dif_pos h1]
          congr 1
          rcases List.mem_cons.mp h1.choose_spec.1 with ha | ha
          · exact absurd (by rw [← h1.choose_spec.2, ha]) hjq
          · exact Subtype.ext (h2.choose_spec.2.trans h1.choose_spec.2.symm)
        · rw [dif_neg h2, dif_neg]
          rintro ⟨r, hr, hreq⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hjq hreq.symm
          · exact h2 ⟨r, hr', hreq⟩
  have hwrite_full : ∀ (g : T → V),
      (fullSitesE U V E).writeOn T g (p, e) =
        ((p.1, fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j), e) := by
    intro g
    unfold SiteFamily.writeOn
    rw [hfold_full T.attach.toList g p.2 (Finset.nodup_toList _)]
    congr 1; congr 1; funext j
    by_cases hj : j ∈ T
    · have hex : ∃ q ∈ T.attach.toList, q.1 = j :=
        ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      rw [dif_pos hex, dif_pos hj]
      congr 1
      exact Subtype.ext hex.choose_spec.2
    · rw [dif_neg hj, dif_neg]
      rintro ⟨q, _, rfl⟩; exact hj q.2
  have hget_full_T : ((fullSitesE U V E).lensOn T).get (p, e) = some (fun q : T => p.2 q.1) := by
    have hall : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true := fun _ => rfl
    change (if h : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true then
        some (fun i : T => (((fullSitesE U V E).lens i.1).get (p, e)).get (h i)) else none) = _
    rw [dif_pos hall]
    rfl
  have hget_F_T' : (F.lensOn T').get (mkEnv p.2 e) =
      some (fun i : T' => p.2 (eTT'.symm i).1) := by
    simp only [SiteFamily.lensOn]
    have h1 : ∀ i : T', (F.lens i.1).get (mkEnv p.2 e) = some (p.2 (eTT'.symm i).1) :=
      fun i => hget p.2 e (eTT'.symm i)
    simp [h1]
  have hsymMat_eq : ∀ (g₁ g₂ : T → V),
      SiteFamily.symMat (κ := T) (V := V) false g₁ g₂ =
        SiteFamily.symMat (κ := T') (V := V) false (g₁ ∘ eTT'.symm) (g₂ ∘ eTT'.symm) := by
    intro g₁ g₂
    simp only [SiteFamily.symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      SiteFamily.twist_false, one_smul]
    have hcard : Fintype.card T = Fintype.card T' := Fintype.card_congr eTT'
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv eTT'.permCongr _ _ fun σ => ?_
    rw [SiteFamily.wordMat_apply, SiteFamily.wordMat_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext i
      simpa [Function.comp, Equiv.permCongr_apply] using congrFun h (eTT'.symm i)
    · intro h; funext q
      have := congrFun h (eTT' q)
      simpa [Function.comp, Equiv.permCongr_apply] using this
  have hL : ((fullSitesE U V E).symProjAt false T *ᵥ
      fun q : FullIdx U V × E => w (mkEnv q.1.2 q.2)) (p, e) =
      ∑ g : T → V, SiteFamily.symMat false (fun q : T => p.2 q.1) g *
        w (mkEnv (fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j) e) := by
    rw [Matrix.mulVec, dotProduct]
    let emb : (T → V) → FullIdx U V × E :=
      fun g => ((p.1, fun j : U => if hj : j ∈ T then g ⟨j, hj⟩ else p.2 j), e)
    have hemb : Function.Injective emb := fun g₁ g₂ h => funext fun q => by
      have := congrFun (congrArg (fun x => x.1.2) h) q.1
      simpa [emb, dif_pos q.2] using this
    have hall_full : ∀ i : T, (((fullSitesE U V E).lens i.1).get (p, e)).isSome = true :=
      fun _ => rfl
    calc ∑ q : FullIdx U V × E, (fullSitesE U V E).symProjAt false T (p, e) q * w (mkEnv q.1.2 q.2)
        = ∑ q ∈ Finset.univ.image emb,
            (fullSitesE U V E).symProjAt false T (p, e) q * w (mkEnv q.1.2 q.2) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          rw [SiteFamily.symProjAt, TC.Lens.op_apply]
          cases hlk : ((fullSitesE U V E).lensOn T).link (p, e) q with
          | none => simp
          | some r =>
            exfalso; apply hq
            obtain ⟨_, hset_eq⟩ := (TC.Lens.link_eq_some_iff ((fullSitesE U V E).lensOn_lawful T)).mp hlk
            refine Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, ?_⟩
            rw [← hset_eq, SiteFamily.lensOn]
            dsimp only
            rw [if_pos hall_full, hwrite_full]
      _ = ∑ g : T → V, (fullSitesE U V E).symProjAt false T (p, e) (emb g) * w (mkEnv (emb g).1.2 e) :=
          Finset.sum_image fun _ _ _ _ h => hemb h
      _ = _ := by
          refine Finset.sum_congr rfl fun g _ => ?_
          congr 1
          rw [SiteFamily.symProjAt, TC.Lens.op_apply,
            (TC.Lens.link_eq_some_iff ((fullSitesE U V E).lensOn_lawful T)).mpr
              ⟨hget_full_T, by rw [SiteFamily.lensOn]; dsimp only; rw [if_pos hall_full, hwrite_full]⟩]
          rfl
  have hR : (F.symProjAt false T' *ᵥ w) (mkEnv p.2 e) =
      ∑ g' : T' → V, SiteFamily.symMat false (fun i : T' => p.2 (eTT'.symm i).1) g' *
        w (mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else p.2 j) e) := by
    rw [Matrix.mulVec, dotProduct]
    let emb : (T' → V) → LowEnv P k κ :=
      fun g' => mkEnv (fun j : U => if hj : j ∈ T then g' (eTT' ⟨j, hj⟩) else p.2 j) e
    have hemb : Function.Injective emb := fun g₁ g₂ h => funext fun i => by
      have := congrFun (hfull_get_inj _ _ e h) (eTT'.symm i).1
      simpa [dif_pos (eTT'.symm i).2] using this
    have hall_F : ∀ i : T', ((F.lens i.1).get (mkEnv p.2 e)).isSome = true :=
      fun i => by rw [show (F.lens i.1).get (mkEnv p.2 e) = some (p.2 (eTT'.symm i).1) from
        hget p.2 e (eTT'.symm i)]; rfl
    calc ∑ e' : LowEnv P k κ, F.symProjAt false T' (mkEnv p.2 e) e' * w e'
        = ∑ e' ∈ Finset.univ.image emb, F.symProjAt false T' (mkEnv p.2 e) e' * w e' := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun e' _ he' => ?_
          rw [SiteFamily.symProjAt, TC.Lens.op_apply]
          cases hlk : (F.lensOn T').link (mkEnv p.2 e) e' with
          | none => simp
          | some r =>
            exfalso; apply he'
            obtain ⟨_, hset_eq⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T')).mp hlk
            refine Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, ?_⟩
            rw [← hset_eq, SiteFamily.lensOn]
            dsimp only
            rw [if_pos hall_F, hwrite_F]
      _ = ∑ g' : T' → V, F.symProjAt false T' (mkEnv p.2 e) (emb g') * w (emb g') :=
          Finset.sum_image fun _ _ _ _ h => hemb h
      _ = _ := by
          refine Finset.sum_congr rfl fun g' _ => ?_
          congr 1
          rw [SiteFamily.symProjAt, TC.Lens.op_apply,
            (TC.Lens.link_eq_some_iff (F.lensOn_lawful T')).mpr
              ⟨hget_F_T', by rw [SiteFamily.lensOn]; dsimp only; rw [if_pos hall_F, hwrite_F]⟩]
          rfl
  rw [hL, hR]
  refine Fintype.sum_equiv (Equiv.arrowCongr eTT' (Equiv.refl V)) _ _ fun g => ?_
  have h1 : (fun i : T' => p.2 (eTT'.symm i).1) = (fun q : T => p.2 q.1) ∘ eTT'.symm := rfl
  have h2 : Equiv.arrowCongr eTT' (Equiv.refl V) g = g ∘ eTT'.symm := rfl
  rw [h1, h2, ← hsymMat_eq]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

private theorem mem_fullSectorE_of_forall {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (a : ℕ)
    (φ : EuclideanSpace ℂ (FullIdx ι V × E))
    (h : ∀ T : Finset ι, T.card = a + 1 → (fullSitesE ι V E).symProjAt false T *ᵥ φ.ofLp = 0) :
    φ ∈ fullSectorE ι V E false a :=
  ((fullSitesE ι V E).mem_sector_iff_forall false a Finset.univ φ).mpr fun T _ hT => h T hT

private theorem symProjAt_dec_congr {Ω ι V : Type*}
    {d1 d2 : DecidableEq Ω} {di1 di2 : DecidableEq ι} {dv1 dv2 : DecidableEq V}
    (F : SiteFamily Ω ι V) (t : Bool) (S : Finset ι) :
    @SiteFamily.symProjAt Ω ι V d1 di1 dv1 F t S =
      @SiteFamily.symProjAt Ω ι V d2 di2 dv2 F t S := by
  cases Subsingleton.elim d1 d2
  cases Subsingleton.elim di1 di2
  cases Subsingleton.elim dv1 dv2
  rfl

private theorem sum_normSq_braFO_slice {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ) (U : Finset (Fin P.L))
    (hU : U ⊆ sites) (v : PsiCfg P k κ → ℂ)
    (hv : ∀ ω : PsiCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U) → v ω = 0) :
    ∑ s ∈ U, ∑ ω' : MidCfg P k κ,
        ‖(braFO P k κ s *ᵥ
          (liftEnv P k κ ((envFreshSites P k κ true).sectorProj false a sites) *ᵥ v)) ω'‖ ^ 2 ≤
      (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  classical
  let Spec : Type := ((Fin 2 × P.Junk) × LC.Ref k) × (U → TC.Dat k) ×
    ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
  let validRest : ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) → Prop :=
    fun rest => ∀ j : {j : Fin P.L // j ∉ U}, j.1 ∈ sites → isSlotTagC P j.1 (rest j) = false
  let mkEnv : (U → TC.Dat k) → Spec → LowEnv P k κ := fun f spec j =>
    if hj : j ∈ U then some (slotLab P j (.tagC (spec.2.1 ⟨j, hj⟩) (f ⟨j, hj⟩)))
    else spec.2.2 ⟨j, hj⟩
  let fullToPsi : FullIdx U (TC.Dat k) × Spec → PsiCfg P k κ :=
    fun ⟨p, spec⟩ => (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, mkEnv p.2 spec)
  let holeToMid : HoleIdx U (TC.Dat k) × Spec → MidCfg P k κ :=
    fun ⟨hole, spec⟩ =>
      ((spec.2.1 hole.1, spec.1.1.1, spec.1.1.2), spec.1.2, fun j =>
        if hj : j = hole.1.1 then none
        else if hjU : j ∈ U then
          some (slotLab P j (.tagC (spec.2.1 ⟨j, hjU⟩) (hole.2 ⟨⟨j, hjU⟩, fun h => hj (congrArg Subtype.val h)⟩)))
        else spec.2.2 ⟨j, hjU⟩)
  set G := (envFreshSites P k κ true).sectorProj false a sites
  set x : PsiCfg P k κ → ℂ := liftEnv P k κ G *ᵥ v
  have hx_slice : ∀ (a₁ : (TC.Dat k × Fin 2) × P.Junk) (r₁ : LC.Ref k) (e : LowEnv P k κ),
      x (a₁, r₁, e) = (G *ᵥ fun e' => v (a₁, r₁, e')) e := by
    intro a₁ r₁ e
    rw [show x (a₁, r₁, e) = (liftEnv P k κ G *ᵥ v) (a₁, r₁, e) from rfl,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp [liftEnv, Matrix.mulVec, dotProduct]
      · intro r _ hr; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, hr.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, ha'.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hx_supp : ∀ ω : PsiCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U) → x ω = 0 := by
    intro ω hω
    have hcomm := envSites_sectorProj_preserves_tag P (envFreshSites P k κ true) (isSlotTagC P)
      (envFreshC_preserves_tagC P) sites a U
    have hproj : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagC P j (e j) = true ↔ j ∈ U)
        then (1 : ℂ) else 0) *ᵥ (fun e => v (ω.1, ω.2.1, e)) = fun e => v (ω.1, ω.2.1, e) := by
      funext e; rw [Matrix.mulVec_diagonal]; split_ifs with h; exact one_mul _; rw [hv _ h, zero_mul]
    rw [hx_slice, ← hproj, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, if_neg hω, zero_mul]
  have hfull_inj : Function.Injective fullToPsi := by
    rintro ⟨⟨a₁, f₁⟩, ⟨⟨h₁, z₁⟩, r₁⟩, u₁, rest₁⟩ ⟨⟨a₂, f₂⟩, ⟨⟨h₂, z₂⟩, r₂⟩, u₂, rest₂⟩ heq
    have ha : a₁ = a₂ := congrArg (fun ω => ω.1.1.1) heq
    have hh : h₁ = h₂ := congrArg (fun ω => ω.1.1.2) heq
    have hz : z₁ = z₂ := congrArg (fun ω => ω.1.2) heq
    have hr : r₁ = r₂ := congrArg (fun ω => ω.2.1) heq
    have he := congrArg (fun ω => ω.2.2) heq
    subst ha hh hz hr
    have hu : u₁ = u₂ := funext fun j => by
      have hj := congrFun he j.1
      simp only [fullToPsi, mkEnv, dif_pos j.2, Option.some.injEq] at hj
      exact (slotLab_tagC_inj P j.1 hj).1
    have hf : f₁ = f₂ := funext fun j => by
      have hj := congrFun he j.1
      simp only [fullToPsi, mkEnv, dif_pos j.2, Option.some.injEq] at hj
      exact (slotLab_tagC_inj P j.1 hj).2
    have hrest : rest₁ = rest₂ := funext fun j => by
      have hj := congrFun he j.1
      simpa [fullToPsi, mkEnv, dif_neg j.2] using hj
    subst hu hf hrest; rfl
  let φ : EuclideanSpace ℂ (FullIdx U (TC.Dat k) × Spec) :=
    WithLp.toLp 2 fun q => if validRest q.2.2.2 then x (fullToPsi q) else 0
  have hφ_mem : φ ∈ fullSectorE U (TC.Dat k) Spec false a := by
    rw [fullSectorE]
    refine ((fullSitesE U (TC.Dat k) Spec).mem_sector_iff_forall false a Finset.univ φ).mpr ?_
    intro T _ hTcard
    funext ⟨p, spec⟩
    have hpres_spec : ∀ q : FullIdx U (TC.Dat k) × Spec,
        (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q ≠ 0 → q.2 = spec := by
      intro q hne
      rw [SiteFamily.symProjAt, TC.Lens.op_apply] at hne
      cases hlk : ((fullSitesE U (TC.Dat k) Spec).lensOn T).link (p, spec) q with
      | none => simp [hlk] at hne
      | some r =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
          ((fullSitesE U (TC.Dat k) Spec).lensOn_lawful T)).mp hlk
        have hwr : ∀ (l : List T) (x₀ : FullIdx U (TC.Dat k) × Spec),
            (l.foldr (fun (i : T) y => ((fullSitesE U (TC.Dat k) Spec).lens i.1).set y (r.2 i)) x₀).2 = x₀.2 := by
          intro l x₀; induction l with
          | nil => rfl
          | cons i tl ih => simp only [List.foldr_cons]; exact ih
        have := congrArg Prod.snd hset
        rw [SiteFamily.lensOn] at this
        dsimp only at this
        split_ifs at this
        · exact ((hwr T.attach.toList (p, spec)).symm.trans this).symm
        · exact this.symm
    by_cases hvr : validRest spec.2.2
    · let T' : Finset (Fin P.L) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT'_sub : T' ⊆ sites := fun j hj => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj; exact hU u.2
      have hT'_card : T'.card = a + 1 := by rw [Finset.card_map]; exact hTcard
      have hG_ker : (envFreshSites P k κ true).symProjAt false T' *ᵥ
          (fun e => x (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, e)) = 0 := by
        let w₀ : LowEnv P k κ → ℂ := fun e => x (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, e)
        have hw₀ : w₀ = G *ᵥ (fun e' => v (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, e')) :=
          funext fun e => hx_slice _ _ e
        have hself : G *ᵥ w₀ = w₀ := by
          rw [hw₀, Matrix.mulVec_mulVec, (envFreshSites P k κ true).sectorProj_mul_self]
        exact ((envFreshSites P k κ true).mem_sector_iff_forall false a sites
            (WithLp.toLp 2 w₀)).mp
          (((envFreshSites P k κ true).mem_sector_iff_sectorProj false a sites
            (WithLp.toLp 2 w₀)).mpr hself) T' hT'_sub hT'_card
      have hagree : ((fullSitesE U (TC.Dat k) Spec).symProjAt false T *ᵥ φ.ofLp) (p, spec) =
          ((fullSitesE U (TC.Dat k) Spec).symProjAt false T *ᵥ
            fun q => x (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, mkEnv q.1.2 q.2)) (p, spec) := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h0 : (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q = 0
        · simp [h0]
        · have hsp : q.2 = spec := hpres_spec q h0
          have h1 : q.1.1 = p.1 := by
            rw [SiteFamily.symProjAt, TC.Lens.op_apply] at h0
            cases hlk : ((fullSitesE U (TC.Dat k) Spec).lensOn T).link (p, spec) q with
            | none => simp [hlk] at h0
            | some r =>
              obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
                ((fullSitesE U (TC.Dat k) Spec).lensOn_lawful T)).mp hlk
              have hwr : ∀ (l : List T) (x₀ : FullIdx U (TC.Dat k) × Spec),
                  (l.foldr (fun (i : T) y => ((fullSitesE U (TC.Dat k) Spec).lens i.1).set y (r.2 i)) x₀).1.1 = x₀.1.1 := by
                intro l x₀; induction l with
                | nil => rfl
                | cons i tl ih => simp only [List.foldr_cons]; exact ih
              have := congrArg (fun z => z.1.1) hset
              rw [SiteFamily.lensOn] at this
              dsimp only at this
              split_ifs at this
              · exact ((hwr T.attach.toList (p, spec)).symm.trans this).symm
              · exact this.symm
          simp [φ, hsp, h1, hvr, fullToPsi]
      rw [hagree]
      have hpb_eq := symProjAt_pullback_of_embed P (envFreshSites P k κ true) U mkEnv
        (fun f sp j => envFreshC_lens_get_tagC P j.1 _ _ _ (dif_pos j.2))
        (fun f sp j v' => by
          rw [envFreshC_lens_set_tagC P j.1 _ _ v' _ (dif_pos j.2)]
          funext i; by_cases hi : i = j.1
          · subst hi; simp [mkEnv, j.2]
          · simp only [Function.update_of_ne hi, mkEnv]
            by_cases hiU : i ∈ U
            · simp [hiU, show (⟨i, hiU⟩ : U) ≠ j from fun h => hi (congrArg Subtype.val h)]
            · simp [hiU])
        (fun f₁ f₂ sp h => funext fun j => by
          have := congrFun h j.1
          simp only [mkEnv, dif_pos j.2, Option.some.injEq] at this
          exact (slotLab_tagC_inj P j.1 this).2)
        T p spec (fun e => x (((p.1, spec.1.1.1), spec.1.1.2), spec.1.2, e))
      change _ = 0
      exact hpb_eq.trans (congrFun hG_ker (mkEnv p.2 spec))
    · simp only [Pi.zero_apply]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h0 : (fullSitesE U (TC.Dat k) Spec).symProjAt false T (p, spec) q = 0
      · simp [h0]
      · simp [φ, hpres_spec q h0, hvr]
  have hpb := (hPB a).norm_conjTranspose_sq_le U (TC.Dat k) Spec φ hφ_mem
  have hφ_norm : ‖φ‖ ^ 2 ≤ ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
    have h1 : ‖φ‖ ^ 2 ≤ ∑ ω : PsiCfg P k κ, ‖x ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ q : FullIdx U (TC.Dat k) × Spec, ‖φ q‖ ^ 2
          ≤ ∑ q : FullIdx U (TC.Dat k) × Spec, ‖x (fullToPsi q)‖ ^ 2 :=
            Finset.sum_le_sum fun q _ => by
              change ‖(if validRest q.2.2.2 then x (fullToPsi q) else 0)‖ ^ 2 ≤ _
              split_ifs; exact le_rfl; simp
        _ = ∑ ω ∈ Finset.univ.image fullToPsi, ‖x ω‖ ^ 2 :=
            (Finset.sum_image (f := fun ω => ‖x ω‖ ^ 2) fun _ _ _ _ h => hfull_inj h).symm
        _ ≤ ∑ ω : PsiCfg P k κ, ‖x ω‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h2 : ∑ ω : PsiCfg P k κ, ‖x ω‖ ^ 2 ≤ ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 :=
      normSq_hermIdem_mulVec_le
        (liftEnv_isHermitian P ((envFreshSites P k κ true).sectorProj_isHermitian _ _ _))
        (by rw [← liftEnv_mul, (envFreshSites P k κ true).sectorProj_mul_self]) v
    exact h1.trans h2
  have hLHS : ∑ s ∈ U, ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ x) ω'‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard_dat : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
    have hsum_split : (∑ q : HoleIdx U (TC.Dat k) × Spec,
        ‖(Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ) q‖ ^ 2) =
        ∑ s : U, ∑ f : {j : U // j ≠ s} → TC.Dat k, ∑ spec : Spec,
          ‖((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨s, f⟩, spec)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
      rfl
    rw [hsum_split, ← Finset.sum_coe_sort U]
    refine Finset.sum_le_sum fun s _ => ?_
    have hact : ∀ (f : {j : U // j ≠ s} → TC.Dat k) (spec : Spec), validRest spec.2.2 →
        ((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨s, f⟩, spec) =
          (braFO P k κ s.1 *ᵥ x) (holeToMid (⟨s, f⟩, spec)) := by
      intro f spec hvr
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hspec : (∑ p : FullIdx U (TC.Dat k), ∑ spec' : Spec,
          ((insertVE U (TC.Dat k) Spec)ᴴ) (⟨s, f⟩, spec) (p, spec') * φ.ofLp (p, spec')) =
          ∑ p : FullIdx U (TC.Dat k),
            star (insertV U (TC.Dat k) p ⟨s, f⟩) * φ.ofLp (p, spec) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single spec]
        · simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro spec' _ hsp; simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hsp]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hspec' : (∑ af : TC.Dat k, ∑ g : U → TC.Dat k, ∑ spec' : Spec,
          ((insertVE U (TC.Dat k) Spec)ᴴ) (⟨s, f⟩, spec) ((af, g), spec') *
            φ.ofLp ((af, g), spec')) =
          ∑ af : TC.Dat k, ∑ g : U → TC.Dat k,
            star (insertV U (TC.Dat k) (af, g) ⟨s, f⟩) * φ.ofLp ((af, g), spec) := by
        simpa [Fintype.sum_prod_type] using hspec
      rw [hspec']
      let mkFull : TC.Dat k → FullIdx U (TC.Dat k) := fun af =>
        (af, fun j => if hj : j = s then af else f ⟨j, hj⟩)
      have hL : (∑ af : TC.Dat k, ∑ g : U → TC.Dat k,
          star (insertV U (TC.Dat k) (af, g) ⟨s, f⟩) * φ.ofLp ((af, g), spec)) =
          ∑ af : TC.Dat k, ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) * x (fullToPsi (mkFull af, spec)) := by
        refine Finset.sum_congr rfl fun af _ => ?_
        rw [Finset.sum_eq_single (mkFull af).2]
        · have hcond : (af = (mkFull af).2 s) ∧ ∀ j : {j : U // j ≠ s}, (mkFull af).2 j.1 = f j :=
            ⟨by simp [mkFull], fun j => by simp [mkFull, j.2]⟩
          rw [insertV_apply, if_pos hcond, hcard_dat, star_inv₀, Complex.star_def,
            Complex.conj_ofReal]
          change _ * (if validRest spec.2.2 then x (fullToPsi (mkFull af, spec)) else 0) = _
          rw [if_pos hvr, Nat.cast_pow, Nat.cast_ofNat]
        · intro g _ hg
          simp only [insertV_apply]
          rw [if_neg, star_zero, zero_mul]
          rintro ⟨h1, h2⟩
          apply hg; funext j; by_cases hj : j = s
          · subst hj; simpa [mkFull] using h1.symm
          · simpa [mkFull, dif_neg hj] using h2 ⟨j, hj⟩
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : (∑ ω : PsiCfg P k κ, braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) ω * x ω) =
          ∑ af : TC.Dat k, ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) * x (fullToPsi (mkFull af, spec)) := by
        let emb : TC.Dat k → PsiCfg P k κ := fun af => fullToPsi (mkFull af, spec)
        have hemb : Function.Injective emb := fun af₁ af₂ h => congrArg (fun ω => ω.1.1.1) h
        calc ∑ ω : PsiCfg P k κ, braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) ω * x ω
            = ∑ ω ∈ Finset.univ.image emb, braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) ω * x ω := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
              rw [show braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) ω = 0 from ?_, zero_mul]
              simp only [braFO, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, href, _, hupd, hs_tag⟩
              apply hω
              refine Finset.mem_image.mpr ⟨ω.1.1.1, Finset.mem_univ _, ?_⟩
              obtain ⟨hh, hz⟩ := Prod.mk.inj hhz
              refine Prod.ext (Prod.ext (Prod.ext rfl hh) hz) (Prod.ext href ?_)
              funext j
              by_cases hj : j = s.1
              · subst hj; simp [emb, mkFull, mkEnv, fullToPsi, hs_tag, holeToMid]
              · have := congrFun hupd j
                simp only [Function.update_of_ne hj] at this
                simp only [emb, fullToPsi, mkEnv, mkFull, holeToMid] at this ⊢
                rw [this, dif_neg hj]
                by_cases hjU : j ∈ U
                · rw [dif_pos hjU, dif_pos hjU, dif_neg (fun h => hj (congrArg Subtype.val h))]
                · rw [dif_neg hjU, dif_neg hjU]
          _ = ∑ af : TC.Dat k, braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) (emb af) * x (emb af) :=
              Finset.sum_image fun _ _ _ _ h => hemb h
          _ = ∑ af : TC.Dat k, ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) * x (emb af) := by
              refine Finset.sum_congr rfl fun af _ => ?_
              congr 1
              have hupd : Function.update (emb af).2.2 s.1 none = (holeToMid (⟨s, f⟩, spec)).2.2 := by
                funext j; by_cases hj : j = s.1
                · subst hj; simp [holeToMid]
                · simp only [Function.update_of_ne hj, emb, fullToPsi, mkEnv, mkFull, holeToMid,
                    dif_neg hj]
                  by_cases hjU : j ∈ U
                  · simp [hjU, show (⟨j, hjU⟩ : U) ≠ s from fun h => hj (congrArg Subtype.val h)]
                  · simp [hjU]
              simp [braFO, holeToMid, emb, fullToPsi, mkEnv, mkFull, s.2, hupd]
      rw [Matrix.mulVec, dotProduct, hL, hR]
    let embM : ({j : U // j ≠ s} → TC.Dat k) × Spec → MidCfg P k κ :=
      fun ⟨f, spec⟩ => holeToMid (⟨s, f⟩, spec)
    have hembM : Function.Injective embM := by
      rintro ⟨f₁, ⟨⟨h₁, z₁⟩, r₁⟩, u₁, rest₁⟩ ⟨f₂, ⟨⟨h₂, z₂⟩, r₂⟩, u₂, rest₂⟩ heq
      have hus : u₁ s = u₂ s := congrArg (fun ω' => ω'.1.1) heq
      have hh : h₁ = h₂ := congrArg (fun ω' => ω'.1.2.1) heq
      have hz : z₁ = z₂ := congrArg (fun ω' => ω'.1.2.2) heq
      have hr : r₁ = r₂ := congrArg (fun ω' => ω'.2.1) heq
      have he := congrArg (fun ω' => ω'.2.2) heq
      subst hh hz hr
      have hu : u₁ = u₂ := funext fun j => by
        by_cases hj : j = s
        · subst hj; exact hus
        · have hj' := congrFun he j.1
          have hne : j.1 ≠ s.1 := fun h => hj (Subtype.ext h)
          simp only [embM, holeToMid, dif_neg hne, dif_pos j.2, Option.some.injEq] at hj'
          exact (slotLab_tagC_inj P j.1 hj').1
      have hf : f₁ = f₂ := funext fun ⟨j, hj⟩ => by
        have hne : j.1 ≠ s.1 := fun h => hj (Subtype.ext h)
        have hj' := congrFun he j.1
        simp only [embM, holeToMid, dif_neg hne, dif_pos j.2, Option.some.injEq] at hj'
        exact (slotLab_tagC_inj P j.1 hj').2
      have hrest : rest₁ = rest₂ := funext fun j => by
        have hne : j.1 ≠ s.1 := fun h => j.2 (h ▸ s.2)
        have hj' := congrFun he j.1
        simpa [embM, holeToMid, dif_neg hne, dif_neg j.2] using hj'
      subst hu hf hrest; rfl
    calc ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s.1 *ᵥ x) ω'‖ ^ 2
        = ∑ ω' ∈ Finset.univ.image embM, ‖(braFO P k κ s.1 *ᵥ x) ω'‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hω' => ?_
          have h0 : (braFO P k κ s.1 *ᵥ x) ω' = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun ω _ => ?_
            by_cases hcond : ∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U
            · rw [show braFO P k κ s.1 ω' ω = 0 from ?_, zero_mul]
              simp only [braFO, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, href, hs_none, hupd, hs_tag⟩
              apply hω'
              have hchoose : ∀ j : U, ∃ u a, ω.2.2 j.1 = some (slotLab P j.1 (.tagC u a)) :=
                fun j => (isSlotTagC_eq_true_iff P j.1 _).mp ((hcond j.1 (hU j.2)).mpr j.2)
              let uFn : U → TC.Dat k := fun j => (hchoose j).choose
              let aFn : U → TC.Dat k := fun j => (hchoose j).choose_spec.choose
              let spec : Spec := ((ω'.1.2, ω'.2.1), uFn, fun j => ω'.2.2 j.1)
              let f : {j : U // j ≠ s} → TC.Dat k := fun j => aFn j.1
              refine Finset.mem_image.mpr ⟨(f, spec), Finset.mem_univ _, ?_⟩
              refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_)
              · have hs_eq : ω.2.2 s.1 =
                    some (slotLab P s.1 (.tagC (uFn s) (aFn s))) :=
                  (hchoose s).choose_spec.choose_spec
                exact (slotLab_tagC_inj P s.1 (Option.some.inj (hs_eq.symm.trans hs_tag))).1
              · funext j
                by_cases hj : j = s.1
                · subst hj; simp [embM, holeToMid, hs_none]
                · by_cases hjU : j ∈ U
                  · have heq_j := congrFun hupd j
                    simp only [Function.update_of_ne hj] at heq_j
                    simp only [embM, holeToMid, dif_neg hj, dif_pos hjU]
                    rw [← heq_j]
                    exact (hchoose ⟨j, hjU⟩).choose_spec.choose_spec.symm
                  · simp [embM, holeToMid, dif_neg hj, dif_neg hjU, spec]
            · simp [hx_supp ω hcond]
          simp [h0]
      _ = ∑ q : ({j : U // j ≠ s} → TC.Dat k) × Spec, ‖(braFO P k κ s.1 *ᵥ x) (embM q)‖ ^ 2 :=
          Finset.sum_image fun _ _ _ _ h => hembM h
      _ = ∑ f : {j : U // j ≠ s} → TC.Dat k, ∑ spec : Spec,
            ‖(braFO P k κ s.1 *ᵥ x) (holeToMid (⟨s, f⟩, spec))‖ ^ 2 := by
          simp [Fintype.sum_prod_type, embM]
      _ ≤ ∑ f : {j : U // j ≠ s} → TC.Dat k, ∑ spec : Spec,
            ‖((insertVE U (TC.Dat k) Spec)ᴴ *ᵥ φ.ofLp) (⟨s, f⟩, spec)‖ ^ 2 := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun spec _ => ?_
          by_cases hvr : validRest spec.2.2
          · rw [hact f spec hvr]
          · have h0 : (braFO P k κ s.1 *ᵥ x) (holeToMid (⟨s, f⟩, spec)) = 0 := by
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun ω _ => ?_
              by_cases hcond : ∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U
              · rw [show braFO P k κ s.1 (holeToMid (⟨s, f⟩, spec)) ω = 0 from ?_, zero_mul]
                simp only [braFO, Matrix.of_apply]
                rw [if_neg]
                rintro ⟨_, _, _, hupd, _⟩
                apply hvr
                intro j hj
                have hne : j.1 ≠ s.1 := fun h => j.2 (h ▸ s.2)
                have h1 := congrFun hupd j.1
                simp only [Function.update_of_ne hne, holeToMid, dif_neg hne, dif_neg j.2] at h1
                have h2 : isSlotTagC P j.1 (ω.2.2 j.1) = false := by
                  cases hb : isSlotTagC P j.1 (ω.2.2 j.1)
                  · rfl
                  · exact absurd ((hcond j.1 hj).mp hb) j.2
                rwa [← h1]
              · simp [hx_supp ω hcond]
            simp [h0]
  calc ∑ s ∈ U, ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ x) ω'‖ ^ 2
      ≤ ‖Matrix.toEuclideanLin (insertVE U (TC.Dat k) Spec)ᴴ φ‖ ^ 2 := hLHS
    _ ≤ (1 + (a : ℝ) / Fintype.card (TC.Dat k)) * ‖φ‖ ^ 2 := hpb
    _ = (1 + (a : ℝ) / (2 : ℝ) ^ k) * ‖φ‖ ^ 2 := by simp [TC.Dat]
    _ ≤ (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hφ_norm (by positivity)
private theorem sum_normSq_braPair_slice {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ) (U : Finset (Fin P.L))
    (hU : U ⊆ sites) (x : MidCfg P k κ → ℂ)
    (hx : ∀ ω' : MidCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U) → x ω' = 0) :
    ∑ t ∈ U, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ (midJointSectorProj P k κ a sites *ᵥ x)) ω''‖ ^ 2 ≤
      (1 + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  classical
  let V : Type := TC.Dat k × TC.Dat k
  let Spec : Type := ((Fin 2 × P.Junk) × (Fin 2 × Fin 2)) ×
    ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
  let validRest : ({j : Fin P.L // j ∉ U} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) → Prop :=
    fun rest => ∀ j : {j : Fin P.L // j ∉ U}, j.1 ∈ sites → isSlotTagP P j.1 (rest j) = false
  let mkEnv : (U → V) → Spec → LowEnv P k κ := fun f spec j =>
    if hj : j ∈ U then some (slotLab P j (.tagP (f ⟨j, hj⟩).1 (f ⟨j, hj⟩).2))
    else spec.2 ⟨j, hj⟩
  let fullToMid : FullIdx U V × Spec → MidCfg P k κ :=
    fun ⟨p, spec⟩ =>
      ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2), mkEnv p.2 spec)
  let holeToRest : HoleIdx U V × Spec → RestCfg P k κ :=
    fun ⟨hole, spec⟩ =>
      (spec.1.1, spec.1.2, fun j =>
        if hj : j = hole.1.1 then none
        else if hjU : j ∈ U then
          some (slotLab P j (.tagP
            (hole.2 ⟨⟨j, hjU⟩, fun h => hj (congrArg Subtype.val h)⟩).1
            (hole.2 ⟨⟨j, hjU⟩, fun h => hj (congrArg Subtype.val h)⟩).2))
        else spec.2 ⟨j, hjU⟩)
  set G := (envJointSites P k κ).sectorProj false a sites
  set y : MidCfg P k κ → ℂ := midJointSectorProj P k κ a sites *ᵥ x
  have hy_slice : ∀ (a₁ : TC.Dat k × Fin 2 × P.Junk) (r₁ : LC.Ref k) (e : LowEnv P k κ),
      y (a₁, r₁, e) = (G *ᵥ fun e' => x (a₁, r₁, e')) e := by
    intro a₁ r₁ e
    rw [show y (a₁, r₁, e) = (midJointSectorProj P k κ a sites *ᵥ x) (a₁, r₁, e) from rfl,
      midJointSectorProj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct, G]
      · intro r _ hr; refine Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.kroneckerMap_apply, hr.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha'.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hy_supp : ∀ ω' : MidCfg P k κ,
      ¬ (∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U) → y ω' = 0 := by
    intro ω' hω'
    have hcomm := envSites_sectorProj_preserves_tag P (envJointSites P k κ) (isSlotTagP P)
      (envJoint_preserves_tagP P) sites a U
    have hproj : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U)
        then (1 : ℂ) else 0) *ᵥ (fun e => x (ω'.1, ω'.2.1, e)) = fun e => x (ω'.1, ω'.2.1, e) := by
      funext e; rw [Matrix.mulVec_diagonal]; split_ifs with h; exact one_mul _; rw [hx _ h, zero_mul]
    rw [hy_slice, ← hproj, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, if_neg hω', zero_mul]
  have hfull_inj : Function.Injective fullToMid := by
    rintro ⟨⟨⟨i₁, u₁⟩, f₁⟩, ⟨⟨h₁, z₁⟩, c₁, h'₁⟩, rest₁⟩
      ⟨⟨⟨i₂, u₂⟩, f₂⟩, ⟨⟨h₂, z₂⟩, c₂, h'₂⟩, rest₂⟩ heq
    have hu : u₁ = u₂ := congrArg (fun ω' => ω'.1.1) heq
    have hh : h₁ = h₂ := congrArg (fun ω' => ω'.1.2.1) heq
    have hz : z₁ = z₂ := congrArg (fun ω' => ω'.1.2.2) heq
    have hc : c₁ = c₂ := congrArg (fun ω' => ω'.2.1.1) heq
    have hi : i₁ = i₂ := congrArg (fun ω' => ω'.2.1.2.1) heq
    have hh' : h'₁ = h'₂ := congrArg (fun ω' => ω'.2.1.2.2) heq
    have he := congrArg (fun ω' => ω'.2.2) heq
    subst hu hh hz hc hi hh'
    have hf : f₁ = f₂ := funext fun j => by
      have hj := congrFun he j.1
      simp only [fullToMid, mkEnv, dif_pos j.2, Option.some.injEq] at hj
      have := slotLab_tagP_inj P j.1 hj
      exact Prod.ext this.1 this.2
    have hrest : rest₁ = rest₂ := funext fun j => by
      have hj := congrFun he j.1
      simpa [fullToMid, mkEnv, dif_neg j.2] using hj
    subst hf hrest; rfl
  let φ : EuclideanSpace ℂ (FullIdx U V × Spec) :=
    WithLp.toLp 2 fun q => if validRest q.2.2 then y (fullToMid q) else 0
  have hφ_mem : φ ∈ fullSectorE U V Spec false a := by
    refine mem_fullSectorE_of_forall a φ fun T hTcard => ?_
    suffices hzero : (fullSitesE U V Spec).symProjAt false T *ᵥ φ.ofLp = 0 by
      convert hzero
    funext ⟨p, spec⟩
    have hpres_sp : ∀ q : FullIdx U V × Spec,
        (fullSitesE U V Spec).symProjAt false T (p, spec) q ≠ 0 → q.2 = spec ∧ q.1.1 = p.1 := by
      intro q hne
      rw [SiteFamily.symProjAt, TC.Lens.op_apply] at hne
      cases hlk : ((fullSitesE U V Spec).lensOn T).link (p, spec) q with
      | none => simp [hlk] at hne
      | some r =>
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
          ((fullSitesE U V Spec).lensOn_lawful T)).mp hlk
        have hwr : ∀ (l : List T) (x₀ : FullIdx U V × Spec),
            (l.foldr (fun (i : T) z => ((fullSitesE U V Spec).lens i.1).set z (r.2 i)) x₀).2 = x₀.2 ∧
            (l.foldr (fun (i : T) z => ((fullSitesE U V Spec).lens i.1).set z (r.2 i)) x₀).1.1 = x₀.1.1 := by
          intro l x₀; induction l with
          | nil => exact ⟨rfl, rfl⟩
          | cons i tl ih => simp only [List.foldr_cons]; exact ih
        rw [SiteFamily.lensOn] at hset
        dsimp only at hset
        split_ifs at hset
        · have hw := hwr T.attach.toList (p, spec)
          have h1 := (congrArg Prod.snd hset).symm.trans hw.1
          have h2 := (congrArg (fun z => z.1.1) hset).symm.trans hw.2
          exact ⟨h1, h2⟩
        · exact ⟨(congrArg Prod.snd hset).symm, (congrArg (fun z => z.1.1) hset).symm⟩
    by_cases hvr : validRest spec.2
    · let T' : Finset (Fin P.L) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT'_sub : T' ⊆ sites := fun j hj => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj; exact hU u.2
      have hT'_card : T'.card = a + 1 := by rw [Finset.card_map]; exact hTcard
      have hG_ker : (envJointSites P k κ).symProjAt false T' *ᵥ
          (fun e => y ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2), e)) = 0 := by
        let w₀ : LowEnv P k κ → ℂ := fun e =>
          y ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2), e)
        have hw₀ : w₀ = G *ᵥ (fun e' =>
            x ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2), e')) :=
          funext fun e => hy_slice _ _ e
        have hself : G *ᵥ w₀ = w₀ := by
          rw [hw₀, Matrix.mulVec_mulVec, (envJointSites P k κ).sectorProj_mul_self]
        exact ((envJointSites P k κ).mem_sector_iff_forall false a sites
            (WithLp.toLp 2 w₀)).mp
          (((envJointSites P k κ).mem_sector_iff_sectorProj false a sites
            (WithLp.toLp 2 w₀)).mpr hself) T' hT'_sub hT'_card
      have hagree : ((fullSitesE U V Spec).symProjAt false T *ᵥ φ.ofLp) (p, spec) =
          ((fullSitesE U V Spec).symProjAt false T *ᵥ
            fun q => y ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2),
              mkEnv q.1.2 q.2)) (p, spec) := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h0 : (fullSitesE U V Spec).symProjAt false T (p, spec) q = 0
        · simp [h0]
        · obtain ⟨hsp, h1⟩ := hpres_sp q h0
          simp [φ, hsp, h1, hvr, fullToMid]
      rw [hagree]
      have hpb_eq := symProjAt_pullback_of_embed P (envJointSites P k κ) U mkEnv
        (fun f sp j => envJoint_lens_get_tagP P j.1 _ _ _ (dif_pos j.2))
        (fun f sp j v' => by
          rw [envJoint_lens_set_tagP P j.1 _ _ v'.1 v'.2 _ (dif_pos j.2)]
          funext i; by_cases hi : i = j.1
          · subst hi; simp [mkEnv, j.2]
          · simp only [Function.update_of_ne hi, mkEnv]
            by_cases hiU : i ∈ U
            · simp [hiU, show (⟨i, hiU⟩ : U) ≠ j from fun h => hi (congrArg Subtype.val h)]
            · simp [hiU])
        (fun f₁ f₂ sp h => funext fun j => by
          have := congrFun h j.1
          simp only [mkEnv, dif_pos j.2, Option.some.injEq] at this
          have hi := slotLab_tagP_inj P j.1 this
          exact Prod.ext hi.1 hi.2)
        T p spec (fun e => y ((p.1.2, spec.1.1.1, spec.1.1.2), (spec.1.2.1, p.1.1, spec.1.2.2), e))
      dsimp only at hpb_eq
      have hpb0 := hpb_eq.trans (congrFun hG_ker (mkEnv p.2 spec))
      change _ = 0
      refine Eq.trans ?_ hpb0
      refine congrFun (congrArg (fun M => M *ᵥ _) ?_) (p, spec)
      exact symProjAt_dec_congr _ false T
    · simp only [Pi.zero_apply]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h0 : (fullSitesE U V Spec).symProjAt false T (p, spec) q = 0
      · simp [h0]
      · simp [φ, (hpres_sp q h0).1, hvr]
  have hpb := (hPB a).norm_conjTranspose_sq_le U V Spec φ hφ_mem
  have hcard_V : Fintype.card V = 4 ^ k := by
    simp [V, TC.Dat, ← pow_add, show k + k = 2 * k by ring, pow_mul]
  have hsqrt_V : ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ = ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 := by
    rw [hcard_V, inv_pow]
    congr 1
    have h1 : Real.sqrt ((4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      have : ((4 ^ k : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (2 ^ k : ℝ) ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt (by positivity)
    exact_mod_cast h1.trans h2.symm
  have hφ_norm : ‖φ‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
    have h1 : ‖φ‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ q : FullIdx U V × Spec, ‖φ q‖ ^ 2
          ≤ ∑ q : FullIdx U V × Spec, ‖y (fullToMid q)‖ ^ 2 :=
            Finset.sum_le_sum fun q _ => by
              change ‖(if validRest q.2.2 then y (fullToMid q) else 0)‖ ^ 2 ≤ _
              split_ifs; exact le_rfl; simp
        _ = ∑ ω' ∈ Finset.univ.image fullToMid, ‖y ω'‖ ^ 2 :=
            (Finset.sum_image (f := fun ω' => ‖y ω'‖ ^ 2) fun _ _ _ _ h => hfull_inj h).symm
        _ ≤ ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h2 : ∑ ω' : MidCfg P k κ, ‖y ω'‖ ^ 2 ≤ ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
      have hGh : (midJointSectorProj P k κ a sites).IsHermitian := by
        rw [midJointSectorProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ((envJointSites P k κ).sectorProj_isHermitian false a sites).eq]
      have hGp : midJointSectorProj P k κ a sites * midJointSectorProj P k κ a sites =
          midJointSectorProj P k κ a sites := by
        simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          (envJointSites P k κ).sectorProj_mul_self]
      exact normSq_hermIdem_mulVec_le hGh hGp x
    exact h1.trans h2
  have hLHS : ∑ t ∈ U, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ y) ω''‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (insertVE U V Spec)ᴴ φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_split : (∑ q : HoleIdx U V × Spec,
        ‖(Matrix.toEuclideanLin (insertVE U V Spec)ᴴ φ) q‖ ^ 2) =
        ∑ t : U, ∑ f : {j : U // j ≠ t} → V, ∑ spec : Spec,
          ‖((insertVE U V Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma]
      rfl
    rw [hsum_split, ← Finset.sum_coe_sort U]
    refine Finset.sum_le_sum fun t _ => ?_
    have hact : ∀ (f : {j : U // j ≠ t} → V) (spec : Spec), validRest spec.2 →
        ((insertVE U V Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec) =
          (braPair P k κ t.1 *ᵥ y) (holeToRest (⟨t, f⟩, spec)) := by
      intro f spec hvr
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hspec : (∑ p : FullIdx U V, ∑ spec' : Spec,
          ((insertVE U V Spec)ᴴ) (⟨t, f⟩, spec) (p, spec') * φ.ofLp (p, spec')) =
          ∑ p : FullIdx U V, star (insertV U V p ⟨t, f⟩) * φ.ofLp (p, spec) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single spec]
        · simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro spec' _ hsp; simp [insertVE, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hsp]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hspec, Fintype.sum_prod_type]
      let mkFull : V → FullIdx U V := fun iu =>
        (iu, fun j => if hj : j = t then iu else f ⟨j, hj⟩)
      have hL : (∑ iu : V, ∑ g : U → V,
          star (insertV U V (iu, g) ⟨t, f⟩) * φ.ofLp ((iu, g), spec)) =
          ∑ iu : V, (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2) * y (fullToMid (mkFull iu, spec)) := by
        refine Finset.sum_congr rfl fun iu _ => ?_
        rw [Finset.sum_eq_single (mkFull iu).2]
        · have hcond : (iu = (mkFull iu).2 t) ∧ ∀ j : {j : U // j ≠ t}, (mkFull iu).2 j.1 = f j :=
            ⟨by simp [mkFull], fun j => by simp [mkFull, j.2]⟩
          have hstar_val : star (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹) =
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 := by
            rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, hsqrt_V]
          rw [insertV_apply, if_pos hcond, hstar_val]
          change _ * (if validRest spec.2 then y (fullToMid (mkFull iu, spec)) else 0) = _
          rw [if_pos hvr]
        · intro g _ hg
          simp only [insertV_apply]
          rw [if_neg, star_zero, zero_mul]
          rintro ⟨h1, h2⟩
          apply hg; funext j; by_cases hj : j = t
          · subst hj; simpa [mkFull] using h1.symm
          · simpa [mkFull, dif_neg hj] using h2 ⟨j, hj⟩
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : (∑ ω' : MidCfg P k κ, braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) ω' * y ω') =
          ∑ iu : V, (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2) * y (fullToMid (mkFull iu, spec)) := by
        let emb : V → MidCfg P k κ := fun iu => fullToMid (mkFull iu, spec)
        have hemb : Function.Injective emb := fun ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h =>
          Prod.ext (congrArg (fun ω' => ω'.2.1.2.1) h) (congrArg (fun ω' => ω'.1.1) h)
        calc ∑ ω' : MidCfg P k κ, braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) ω' * y ω'
            = ∑ ω' ∈ Finset.univ.image emb,
                braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) ω' * y ω' := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hω' => ?_
              rw [show braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) ω' = 0 from ?_, zero_mul]
              simp only [braPair, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, hch, _, hupd, ht_tag⟩
              apply hω'
              refine Finset.mem_image.mpr ⟨(ω'.2.1.2.1, ω'.1.1), Finset.mem_univ _, ?_⟩
              obtain ⟨hh, hz⟩ := Prod.mk.inj hhz
              obtain ⟨hc, hh'⟩ := Prod.mk.inj hch
              refine Prod.ext (Prod.ext rfl (Prod.ext hh hz))
                (Prod.ext (Prod.ext hc (Prod.ext rfl hh')) ?_)
              funext j
              by_cases hj : j = t.1
              · subst hj; simp [emb, mkFull, mkEnv, fullToMid, ht_tag]
              · have := congrFun hupd j
                simp only [Function.update_of_ne hj] at this
                simp only [emb, fullToMid, mkEnv, mkFull, holeToRest] at this ⊢
                rw [this, dif_neg hj]
                by_cases hjU : j ∈ U
                · rw [dif_pos hjU, dif_pos hjU, dif_neg (fun h => hj (congrArg Subtype.val h))]
                · rw [dif_neg hjU, dif_neg hjU]
          _ = ∑ iu : V, braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) (emb iu) * y (emb iu) :=
              Finset.sum_image fun _ _ _ _ h => hemb h
          _ = _ := by
              refine Finset.sum_congr rfl fun iu _ => ?_
              congr 1
              have hupd : Function.update (emb iu).2.2 t.1 none = (holeToRest (⟨t, f⟩, spec)).2.2 := by
                funext j; by_cases hj : j = t.1
                · subst hj; simp [holeToRest]
                · simp only [Function.update_of_ne hj, emb, fullToMid, mkEnv, mkFull, holeToRest,
                    dif_neg hj]
                  by_cases hjU : j ∈ U
                  · simp [hjU, show (⟨j, hjU⟩ : U) ≠ t from fun h => hj (congrArg Subtype.val h)]
                  · simp [hjU]
              simp [braPair, holeToRest, emb, fullToMid, mkEnv, mkFull, t.2, hupd]
      rw [Matrix.mulVec, dotProduct, hL, hR]
    let embR : ({j : U // j ≠ t} → V) × Spec → RestCfg P k κ :=
      fun ⟨f, spec⟩ => holeToRest (⟨t, f⟩, spec)
    have hembR : Function.Injective embR := by
      rintro ⟨f₁, ⟨hz₁, ch₁⟩, rest₁⟩ ⟨f₂, ⟨hz₂, ch₂⟩, rest₂⟩ heq
      have hhz : hz₁ = hz₂ := congrArg Prod.fst heq
      have hch : ch₁ = ch₂ := congrArg (fun ω'' => ω''.2.1) heq
      have he := congrArg (fun ω'' => ω''.2.2) heq
      subst hhz hch
      have hf : f₁ = f₂ := funext fun ⟨j, hj⟩ => by
        have hne : j.1 ≠ t.1 := fun h => hj (Subtype.ext h)
        have hj' := congrFun he j.1
        simp only [embR, holeToRest, dif_neg hne, dif_pos j.2, Option.some.injEq] at hj'
        have := slotLab_tagP_inj P j.1 hj'
        exact Prod.ext this.1 this.2
      have hrest : rest₁ = rest₂ := funext fun j => by
        have hne : j.1 ≠ t.1 := fun h => j.2 (h ▸ t.2)
        have hj' := congrFun he j.1
        simpa [embR, holeToRest, dif_neg hne, dif_neg j.2] using hj'
      subst hf hrest; rfl
    calc ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t.1 *ᵥ y) ω''‖ ^ 2
        = ∑ ω'' ∈ Finset.univ.image embR, ‖(braPair P k κ t.1 *ᵥ y) ω''‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω'' _ hω'' => ?_
          have h0 : (braPair P k κ t.1 *ᵥ y) ω'' = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun ω' _ => ?_
            by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
            · rw [show braPair P k κ t.1 ω'' ω' = 0 from ?_, zero_mul]
              simp only [braPair, Matrix.of_apply]
              rw [if_neg]
              rintro ⟨hhz, hch, ht_none, hupd, _⟩
              apply hω''
              have hchoose : ∀ j : U, ∃ i u, ω'.2.2 j.1 = some (slotLab P j.1 (.tagP i u)) :=
                fun j => (isSlotTagP_eq_true_iff P j.1 _).mp ((hcond j.1 (hU j.2)).mpr j.2)
              let pFn : U → V := fun j => ((hchoose j).choose, (hchoose j).choose_spec.choose)
              let spec : Spec := ((ω''.1, ω''.2.1), fun j => ω''.2.2 j.1)
              let f : {j : U // j ≠ t} → V := fun j => pFn j.1
              refine Finset.mem_image.mpr ⟨(f, spec), Finset.mem_univ _, ?_⟩
              refine Prod.ext rfl (Prod.ext rfl ?_)
              funext j
              by_cases hj : j = t.1
              · subst hj; simp [embR, holeToRest, ht_none]
              · by_cases hjU : j ∈ U
                · have heq_j := congrFun hupd j
                  simp only [Function.update_of_ne hj] at heq_j
                  simp only [embR, holeToRest, dif_neg hj, dif_pos hjU]
                  rw [← heq_j]
                  exact (hchoose ⟨j, hjU⟩).choose_spec.choose_spec.symm
                · simp [embR, holeToRest, dif_neg hj, dif_neg hjU, spec]
            · simp [hy_supp ω' hcond]
          simp [h0]
      _ = ∑ q : ({j : U // j ≠ t} → V) × Spec, ‖(braPair P k κ t.1 *ᵥ y) (embR q)‖ ^ 2 :=
          Finset.sum_image fun _ _ _ _ h => hembR h
      _ = ∑ f : {j : U // j ≠ t} → V, ∑ spec : Spec,
            ‖(braPair P k κ t.1 *ᵥ y) (holeToRest (⟨t, f⟩, spec))‖ ^ 2 := by
          simp [Fintype.sum_prod_type, embR]
      _ ≤ ∑ f : {j : U // j ≠ t} → V, ∑ spec : Spec,
            ‖((insertVE U V Spec)ᴴ *ᵥ φ.ofLp) (⟨t, f⟩, spec)‖ ^ 2 := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun spec _ => ?_
          by_cases hvr : validRest spec.2
          · rw [hact f spec hvr]
          · have h0 : (braPair P k κ t.1 *ᵥ y) (holeToRest (⟨t, f⟩, spec)) = 0 := by
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun ω' _ => ?_
              by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
              · rw [show braPair P k κ t.1 (holeToRest (⟨t, f⟩, spec)) ω' = 0 from ?_, zero_mul]
                simp only [braPair, Matrix.of_apply]
                rw [if_neg]
                rintro ⟨_, _, _, hupd, _⟩
                apply hvr
                intro j hj
                have hne : j.1 ≠ t.1 := fun h => j.2 (h ▸ t.2)
                have h1 := congrFun hupd j.1
                simp only [Function.update_of_ne hne, holeToRest, dif_neg hne, dif_neg j.2] at h1
                have h2 : isSlotTagP P j.1 (ω'.2.2 j.1) = false := by
                  cases hb : isSlotTagP P j.1 (ω'.2.2 j.1)
                  · rfl
                  · exact absurd ((hcond j.1 hj).mp hb) j.2
                rwa [← h1]
              · simp [hy_supp ω' hcond]
            simp [h0]
  calc ∑ t ∈ U, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ y) ω''‖ ^ 2
      ≤ ‖Matrix.toEuclideanLin (insertVE U V Spec)ᴴ φ‖ ^ 2 := hLHS
    _ ≤ (1 + (a : ℝ) / Fintype.card V) * ‖φ‖ ^ 2 := hpb
    _ = (1 + (a : ℝ) / (4 : ℝ) ^ k) * ‖φ‖ ^ 2 := by rw [hcard_V]; push_cast; rfl
    _ ≤ (1 + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hφ_norm (by positivity)

end LAppOrderedMassAux

/-- `PortBound` on the returning `C`-out list (`[L11]`(4)):
`∑_{s ∈ sites} ‖braFO s *ᵥ (G_C *ᵥ v)‖² ≤ (1 + a / 2^k) ‖v‖²`. -/
theorem sum_normSq_braFO_sector_le (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ)
    (v : PsiCfg P k κ → ℂ) :
    ∑ s ∈ sites, ∑ ω' : MidCfg P k κ,
        ‖(braFO P k κ s *ᵥ
          (liftEnv P k κ ((envFreshSites P k κ true).sectorProj false a sites) *ᵥ v)) ω'‖ ^ 2 ≤
      (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
  set G := (envFreshSites P k κ true).sectorProj false a sites
  let slice : Finset (Fin P.L) → PsiCfg P k κ → ℂ := fun U ω =>
    if ∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U then v ω else 0
  let tagSet : LowEnv P k κ → Finset (Fin P.L) := fun e =>
    sites.filter fun j => isSlotTagC P j (e j) = true
  have hmem_iff : ∀ (U : Finset (Fin P.L)) (hU : U ⊆ sites) (e : LowEnv P k κ),
      (∀ j ∈ sites, isSlotTagC P j (e j) = true ↔ j ∈ U) ↔ tagSet e = U := by
    intro U hU e
    constructor
    · intro h; ext j; simp only [tagSet, Finset.mem_filter]
      exact ⟨fun ⟨hj, ht⟩ => (h j hj).mp ht, fun hj => ⟨hU hj, (h j (hU hj)).mpr hj⟩⟩
    · intro h j hj; rw [← h]; simp [tagSet, hj]
  have hv_sum : v = ∑ U ∈ sites.powerset, slice U := by
    funext ω; rw [Finset.sum_apply, Finset.sum_eq_single (tagSet ω.2.2)]
    · have h := (hmem_iff (tagSet ω.2.2) (Finset.filter_subset _ _) ω.2.2).mpr rfl
      exact (if_pos h).symm
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω.2.2).mp (Ne.symm hne)
      exact if_neg this
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hnorm_sum : ∑ U ∈ sites.powerset, ∑ ω : PsiCfg P k κ, ‖slice U ω‖ ^ 2 =
      ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (tagSet ω.2.2)]
    · have h := (hmem_iff (tagSet ω.2.2) (Finset.filter_subset _ _) ω.2.2).mpr rfl
      exact congrArg (fun z => ‖z‖ ^ 2) (if_pos h)
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω.2.2).mp (Ne.symm hne)
      simp only [slice, if_neg this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hslice_orth : ∀ s ∈ sites, ∀ ω' : MidCfg P k κ,
      ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ v)) ω'‖ ^ 2 =
        ∑ U ∈ sites.powerset.filter (fun U => s ∈ U),
          ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω'‖ ^ 2 := by
    intro s hs ω'
    let U₀ : Finset (Fin P.L) := insert s (sites.filter fun j => isSlotTagC P j (ω'.2.2 j) = true)
    have hU₀_mem : U₀ ∈ sites.powerset.filter (fun U => s ∈ U) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, U₀]
      refine ⟨Finset.insert_subset hs (Finset.filter_subset _ _), Finset.mem_insert_self _ _⟩
    have hvan : ∀ U ∈ sites.powerset, U ≠ U₀ →
        (braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω' = 0 := by
      intro U hU hne
      have hcomm := LAppOrderedMassAux.envSites_sectorProj_preserves_tag P
        (envFreshSites P k κ true) (isSlotTagC P) (LAppOrderedMassAux.envFreshC_preserves_tagC P)
        sites a U
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hcond : ∀ j ∈ sites, isSlotTagC P j (ω.2.2 j) = true ↔ j ∈ U
      · rw [show braFO P k κ s ω' ω = 0 from ?_, zero_mul]
        simp only [braFO, Matrix.of_apply]
        rw [if_neg]
        rintro ⟨_, _, _, hupd, hs_tag⟩
        apply hne
        ext j
        have h1 := (hcond j)
        by_cases hjs : j = s
        · subst hjs
          simp only [U₀, Finset.mem_insert, true_or, iff_true]
          exact (h1 hs).mp ((LAppOrderedMassAux.isSlotTagC_eq_true_iff P j _).mpr ⟨_, _, hs_tag⟩)
        · simp only [U₀, Finset.mem_insert, hjs, false_or, Finset.mem_filter]
          constructor
          · intro hjU
            have hjS : j ∈ sites := Finset.mem_powerset.mp hU hjU
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjs] at heq_j
            exact ⟨hjS, by rwa [← heq_j, h1 hjS]⟩
          · rintro ⟨hjS, ht⟩
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjs] at heq_j
            exact (h1 hjS).mp (by rwa [heq_j])
      · have h0 : (liftEnv P k κ G *ᵥ slice U) ω = 0 := by
          have hslice_eq : (liftEnv P k κ G *ᵥ slice U) ω =
              (G *ᵥ fun e => slice U (ω.1, ω.2.1, e)) ω.2.2 := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single ω.1]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω.2.1]
              · simp [liftEnv, Matrix.mulVec, dotProduct]
              · intro r _ hr; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, hr.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [liftEnv, ha'.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          have hp : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagC P j (e j) = true ↔ j ∈ U)
              then (1 : ℂ) else 0) *ᵥ (fun e => slice U (ω.1, ω.2.1, e)) =
              fun e => slice U (ω.1, ω.2.1, e) := by
            funext e; rw [Matrix.mulVec_diagonal]; simp only [slice]; split_ifs <;> simp
          rw [hslice_eq, ← hp, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_diagonal, if_neg hcond, zero_mul]
        simp [h0]
    have hval : (braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ v)) ω' =
        (braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U₀)) ω' := by
      conv_lhs => rw [hv_sum]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single U₀]
      · intro U hU hne; exact hvan U hU hne
      · intro h0; exact absurd (Finset.mem_filter.mp hU₀_mem).1 h0
    rw [hval, Finset.sum_eq_single U₀]
    · intro U hU hne
      rw [hvan U (Finset.mem_filter.mp hU).1 hne]; simp
    · intro h0; exact absurd hU₀_mem h0
  calc ∑ s ∈ sites, ∑ ω' : MidCfg P k κ,
          ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ v)) ω'‖ ^ 2
      = ∑ s ∈ sites, ∑ U ∈ sites.powerset.filter (fun U => s ∈ U),
          ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω'‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        simp_rw [hslice_orth s hs]
        exact Finset.sum_comm
    _ = ∑ U ∈ sites.powerset, ∑ s ∈ U,
          ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω'‖ ^ 2 := by
        have h1 : ∀ s ∈ sites,
            ∑ U ∈ sites.powerset.filter (fun U => s ∈ U),
              ∑ ω' : MidCfg P k κ, ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω'‖ ^ 2 =
            ∑ U ∈ sites.powerset,
              if s ∈ U then ∑ ω' : MidCfg P k κ,
                ‖(braFO P k κ s *ᵥ (liftEnv P k κ G *ᵥ slice U)) ω'‖ ^ 2 else 0 :=
          fun _ _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU)]
    _ ≤ ∑ U ∈ sites.powerset,
          (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖slice U ω‖ ^ 2 :=
        Finset.sum_le_sum fun U hU =>
          LAppOrderedMassAux.sum_normSq_braFO_slice P hPB sites a U (Finset.mem_powerset.mp hU)
            (slice U) (fun ω hω => if_neg hω)
    _ = (1 + (a : ℝ) / (2 : ℝ) ^ k) * ∑ ω : PsiCfg P k κ, ‖v ω‖ ^ 2 := by
        rw [← Finset.mul_sum, hnorm_sum]

/-- `PortBound` on the joint outward list `(I_t, O_t)` (`[L11]`(3), site dimension `N = 4^k`):
`∑_{t ∈ sites} ‖braPair t *ᵥ (G_P *ᵥ x)‖² ≤ (1 + a / 4^k) ‖x‖²`. -/
theorem sum_normSq_braPair_sector_le (hPB : PortBound) (sites : Finset (Fin P.L)) (a : ℕ)
    (x : MidCfg P k κ → ℂ) :
    ∑ t ∈ sites, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ (midJointSectorProj P k κ a sites *ᵥ x)) ω''‖ ^ 2 ≤
      (1 + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
  set G := (envJointSites P k κ).sectorProj false a sites
  set GP := midJointSectorProj P k κ a sites
  let slice : Finset (Fin P.L) → MidCfg P k κ → ℂ := fun U ω' =>
    if ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U then x ω' else 0
  let tagSet : LowEnv P k κ → Finset (Fin P.L) := fun e =>
    sites.filter fun j => isSlotTagP P j (e j) = true
  have hmem_iff : ∀ (U : Finset (Fin P.L)) (hU : U ⊆ sites) (e : LowEnv P k κ),
      (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U) ↔ tagSet e = U := by
    intro U hU e
    constructor
    · intro h; ext j; simp only [tagSet, Finset.mem_filter]
      exact ⟨fun ⟨hj, ht⟩ => (h j hj).mp ht, fun hj => ⟨hU hj, (h j (hU hj)).mpr hj⟩⟩
    · intro h j hj; rw [← h]; simp [tagSet, hj]
  have hx_sum : x = ∑ U ∈ sites.powerset, slice U := by
    funext ω'; rw [Finset.sum_apply, Finset.sum_eq_single (tagSet ω'.2.2)]
    · have h := (hmem_iff (tagSet ω'.2.2) (Finset.filter_subset _ _) ω'.2.2).mpr rfl
      exact (if_pos h).symm
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω'.2.2).mp (Ne.symm hne)
      exact if_neg this
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hnorm_sum : ∑ U ∈ sites.powerset, ∑ ω' : MidCfg P k κ, ‖slice U ω'‖ ^ 2 =
      ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [Finset.sum_eq_single (tagSet ω'.2.2)]
    · have h := (hmem_iff (tagSet ω'.2.2) (Finset.filter_subset _ _) ω'.2.2).mpr rfl
      exact congrArg (fun z => ‖z‖ ^ 2) (if_pos h)
    · intro U hU hne
      have := mt (hmem_iff U (Finset.mem_powerset.mp hU) ω'.2.2).mp (Ne.symm hne)
      simp only [slice, if_neg this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h0
  have hslice_orth : ∀ t ∈ sites, ∀ ω'' : RestCfg P k κ,
      ‖(braPair P k κ t *ᵥ (GP *ᵥ x)) ω''‖ ^ 2 =
        ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
          ‖(braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω''‖ ^ 2 := by
    intro t ht ω''
    let U₀ : Finset (Fin P.L) := insert t (sites.filter fun j => isSlotTagP P j (ω''.2.2 j) = true)
    have hU₀_mem : U₀ ∈ sites.powerset.filter (fun U => t ∈ U) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, U₀]
      refine ⟨Finset.insert_subset ht (Finset.filter_subset _ _), Finset.mem_insert_self _ _⟩
    have hvan : ∀ U ∈ sites.powerset, U ≠ U₀ →
        (braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω'' = 0 := by
      intro U hU hne
      have hcomm := LAppOrderedMassAux.envSites_sectorProj_preserves_tag P
        (envJointSites P k κ) (isSlotTagP P) (LAppOrderedMassAux.envJoint_preserves_tagP P)
        sites a U
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hcond : ∀ j ∈ sites, isSlotTagP P j (ω'.2.2 j) = true ↔ j ∈ U
      · rw [show braPair P k κ t ω'' ω' = 0 from ?_, zero_mul]
        simp only [braPair, Matrix.of_apply]
        rw [if_neg]
        rintro ⟨_, _, _, hupd, ht_tag⟩
        apply hne
        ext j
        have h1 := hcond j
        by_cases hjt : j = t
        · subst hjt
          simp only [U₀, Finset.mem_insert, true_or, iff_true]
          exact (h1 ht).mp ((LAppOrderedMassAux.isSlotTagP_eq_true_iff P j _).mpr ⟨_, _, ht_tag⟩)
        · simp only [U₀, Finset.mem_insert, hjt, false_or, Finset.mem_filter]
          constructor
          · intro hjU
            have hjS : j ∈ sites := Finset.mem_powerset.mp hU hjU
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjt] at heq_j
            exact ⟨hjS, by rwa [← heq_j, h1 hjS]⟩
          · rintro ⟨hjS, htag⟩
            have heq_j := congrFun hupd j
            simp only [Function.update_of_ne hjt] at heq_j
            exact (h1 hjS).mp (by rwa [heq_j])
      · have h0 : (GP *ᵥ slice U) ω' = 0 := by
          have hslice_eq : (GP *ᵥ slice U) ω' =
              (G *ᵥ fun e => slice U (ω'.1, ω'.2.1, e)) ω'.2.2 := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single ω'.1]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω'.2.1]
              · simp [GP, midJointSectorProj, Matrix.kroneckerMap_apply,
                  Matrix.mulVec, dotProduct, G]
              · intro r _ hr; refine Finset.sum_eq_zero fun _ _ => by
                  simp [GP, midJointSectorProj, Matrix.kroneckerMap_apply, hr.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by
                simp [GP, midJointSectorProj, Matrix.kroneckerMap_apply, Matrix.one_apply, ha'.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          have hp : (Matrix.diagonal fun e => if (∀ j ∈ sites, isSlotTagP P j (e j) = true ↔ j ∈ U)
              then (1 : ℂ) else 0) *ᵥ (fun e => slice U (ω'.1, ω'.2.1, e)) =
              fun e => slice U (ω'.1, ω'.2.1, e) := by
            funext e; rw [Matrix.mulVec_diagonal]; simp only [slice]; split_ifs <;> simp
          rw [hslice_eq, ← hp, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_diagonal, if_neg hcond, zero_mul]
        simp [h0]
    have hval : (braPair P k κ t *ᵥ (GP *ᵥ x)) ω'' =
        (braPair P k κ t *ᵥ (GP *ᵥ slice U₀)) ω'' := by
      conv_lhs => rw [hx_sum]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single U₀]
      · intro U hU hne; exact hvan U hU hne
      · intro h0; exact absurd (Finset.mem_filter.mp hU₀_mem).1 h0
    rw [hval, Finset.sum_eq_single U₀]
    · intro U hU hne
      rw [hvan U (Finset.mem_filter.mp hU).1 hne]; simp
    · intro h0; exact absurd hU₀_mem h0
  calc ∑ t ∈ sites, ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ (GP *ᵥ x)) ω''‖ ^ 2
      = ∑ t ∈ sites, ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
          ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω''‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp_rw [hslice_orth t ht]
        exact Finset.sum_comm
    _ = ∑ U ∈ sites.powerset, ∑ t ∈ U,
          ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω''‖ ^ 2 := by
        have h1 : ∀ t ∈ sites,
            ∑ U ∈ sites.powerset.filter (fun U => t ∈ U),
              ∑ ω'' : RestCfg P k κ, ‖(braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω''‖ ^ 2 =
            ∑ U ∈ sites.powerset,
              if t ∈ U then ∑ ω'' : RestCfg P k κ,
                ‖(braPair P k κ t *ᵥ (GP *ᵥ slice U)) ω''‖ ^ 2 else 0 :=
          fun _ _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU)]
    _ ≤ ∑ U ∈ sites.powerset,
          (1 + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖slice U ω'‖ ^ 2 :=
        Finset.sum_le_sum fun U hU =>
          LAppOrderedMassAux.sum_normSq_braPair_slice P hPB sites a U (Finset.mem_powerset.mp hU)
            (slice U) (fun ω' hω' => if_neg hω')
    _ = (1 + (a : ℝ) / (4 : ℝ) ^ k) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
        rw [← Finset.mul_sum, hnorm_sum]

/-- Total squared return norm on `ψ_π` (`[L11]`(4) and `[L20]`(3), for `LAppRetained`):
`∑_s ‖Q_s ψ_π‖² = ∑_s ‖braFO s *ᵥ ψ_π‖² ≤ 66 ‖ψ_π‖² + 2 n^4 (1/2)^(32 n + 1)`. -/
theorem sum_normSq_braFO_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
        ‖(braFO P k (TC.Dat k) s *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2 ≤
      66 * ∑ ω : PsiCfg P k (TC.Dat k),
          ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ ω‖ ^ 2 +
        2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  set GC := liftEnv P k (TC.Dat k)
    ((envFreshSites P k (TC.Dat k) true).sectorProj false (Cr * 2 ^ k) (slotSet P (!π)))
  have hsplit : ∀ (s : Fin P.L) (ω' : MidCfg P k (TC.Dat k)),
      ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 ≤
        2 * ‖(braFO P k (TC.Dat k) s *ᵥ (GC *ᵥ v)) ω'‖ ^ 2 +
        2 * ‖(braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω'‖ ^ 2 := by
    intro s ω'
    have hEq : (braFO P k (TC.Dat k) s *ᵥ v) ω' =
        (braFO P k (TC.Dat k) s *ᵥ (GC *ᵥ v)) ω' +
        (braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω' := by
      have hv : v = GC *ᵥ v + (1 - GC) *ᵥ v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      conv_lhs => rw [hv, Matrix.mulVec_add, Pi.add_apply]
    rw [hEq]
    exact LAppOrderedMassAux.norm_add_sq_le _ _
  have h1 : ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
      ‖(braFO P k (TC.Dat k) s *ᵥ (GC *ᵥ v)) ω'‖ ^ 2 ≤
      33 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 := by
    have h := sum_normSq_braFO_sector_le P hPB (slotSet P (!π)) (Cr * 2 ^ k) v
    have hcoef : 1 + ((Cr * 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 33 := by
      rw [Cr_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]; norm_num
    rwa [hcoef] at h
  have h2 : ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
      ‖(braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω'‖ ^ 2 ≤
      ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
    calc ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
            ‖(braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω'‖ ^ 2
        ≤ ∑ _s ∈ slotSet P (!π), ∑ ω : PsiCfg P k (TC.Dat k), ‖((1 - GC) *ᵥ v) ω‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => normSq_braFO_mulVec_le P s _
      _ = ((slotSet P (!π)).card : ℝ) * ∑ ω : PsiCfg P k (TC.Dat k), ‖((1 - GC) *ᵥ v) ω‖ ^ 2 := by
          simp
      _ ≤ ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) :=
          mul_le_mul (card_slotSet_le_pow4 P LP hCount (!π))
            (normSq_one_sub_freshCSector_ψ_le P LP S hCount π θ)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  calc ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k), ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2
      ≤ ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          (2 * ‖(braFO P k (TC.Dat k) s *ᵥ (GC *ᵥ v)) ω'‖ ^ 2 +
           2 * ‖(braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω'‖ ^ 2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun ω' _ => hsplit s ω'
    _ = 2 * ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
            ‖(braFO P k (TC.Dat k) s *ᵥ (GC *ᵥ v)) ω'‖ ^ 2 +
        2 * ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
            ‖(braFO P k (TC.Dat k) s *ᵥ ((1 - GC) *ᵥ v)) ω'‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (33 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2) +
        2 * (((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by linarith
    _ = 66 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
        2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring

/-- Convenience form of `sum_normSq_braFO_le` bounded by `133 * π_{last(π)}` (for `LAppRetained`,
`[L20]`(3)). -/
theorem sum_normSq_braFO_le_pi [NeZero D] (hPB : PortBound) {cs : TC.LowConsts}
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
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c)) :
    ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
        ‖(braFO P k (TC.Dat k) s *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2 ≤
      133 * LP.pi (if π then LP.β else LP.c) := by
  have h1 := sum_normSq_braFO_le P hPB LP S hCount π θ
  have h2 := ord_path0_mass_le P LP S π θ hε
  have htail : 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ cs.δ / (4 : ℝ) ^ k := by
    have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith [LP.two_le_n]
    have hpow4 : ((2 : ℝ) ^ k) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 8 := by
      exact pow_le_pow_right₀ hn1 (by norm_num)
    exact (by gcongr; norm_num : 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤
      202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)).trans (tail_atypical_le_δ hn)
  have hδ : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
    LP.δ_div_N_le_pi (by cases π <;> simp)
  linarith

end PortSums

/-! ### Squared-norm bound `W_le` (`[L11]`) -/

section WBounds

open scoped Matrix.Norms.L2Operator

variable {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

namespace LAppOrderedMassAux

private theorem norm_transpose_le {α : Type*} [Fintype α] [DecidableEq α] (M : CMatrix α) :
    ‖Mᵀ‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
  have h1 : (Mᵀ *ᵥ x.ofLp) = star (Mᴴ *ᵥ star x.ofLp) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
  have hnorm_star : ∀ y : α → ℂ, ‖WithLp.toLp 2 (star y)‖ = ‖WithLp.toLp 2 y‖ := fun y => by
    have : ‖WithLp.toLp 2 (star y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (star y)), norm_nonneg (WithLp.toLp 2 y)]
  calc ‖Matrix.toEuclideanLin Mᵀ x‖
      = ‖WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)‖ := rfl
    _ = ‖WithLp.toLp 2 (star (Mᴴ *ᵥ star x.ofLp))‖ := by rw [h1]
    _ = ‖WithLp.toLp 2 (Mᴴ *ᵥ star x.ofLp)‖ := hnorm_star _
    _ ≤ ‖Mᴴ‖ * ‖WithLp.toLp 2 (star x.ofLp)‖ := Matrix.l2_opNorm_mulVec Mᴴ _
    _ = ‖M‖ * ‖x‖ := by rw [Matrix.l2_opNorm_conjTranspose, hnorm_star]

private theorem norm_one_le_one_l2 (k : ℕ) : ‖(1 : CMatrix (TC.Dat k))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp

private theorem op1_ref_commute_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : Fin P.L) (M₁ M₂ : CMatrix (TC.Dat k)) :
    (psiRegs P k κ).op1 .ref M₁ * (psiRegs P k κ).op1 (Oreg t) M₂ =
      (psiRegs P k κ).op1 (Oreg t) M₂ * (psiRegs P k κ).op1 .ref M₁ := by
  exact ((psiRegs P k κ).op1_commute (by simp [Oreg]) M₁ M₂).eq

private theorem op1_ref_commute_slotIn {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : Fin P.L) (M₁ M₂ : CMatrix (TC.Dat k)) :
    (psiRegs P k κ).op1 .ref M₁ * (psiRegs P k κ).op1 (Ireg s) M₂ =
      (psiRegs P k κ).op1 (Ireg s) M₂ * (psiRegs P k κ).op1 .ref M₁ := by
  exact ((psiRegs P k κ).op1_commute (by simp [Ireg]) M₁ M₂).eq

private theorem Γ_op1_ref_Oreg_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (s t : Fin P.L) (D₀ E₀ : CMatrix (TC.Dat k)) :
    Γ P k κ s t * (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Oreg t) E₀ =
      braPair P k κ t * midCenterOp P k κ D₀ E₀ᵀ * braFO P k κ s := by
  calc Γ P k κ s t * (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Oreg t) E₀
      = Γ P k κ s t * ((psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Oreg t) E₀) :=
        Matrix.mul_assoc _ _ _
    _ = Γ P k κ s t * ((psiRegs P k κ).op1 (Oreg t) E₀ * (psiRegs P k κ).op1 .ref D₀) := by
        rw [op1_ref_commute_slotOut]
    _ = (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E₀) * (psiRegs P k κ).op1 .ref D₀ :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ) * (psiRegs P k κ).op1 .ref D₀ := by
        rw [move_E_across_bell]
    _ = Γ P k κ s t * ((psiRegs P k κ).op1 (Ireg s) E₀ᵀ * (psiRegs P k κ).op1 .ref D₀) :=
        Matrix.mul_assoc _ _ _
    _ = Γ P k κ s t * ((psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ) := by
        rw [← op1_ref_commute_slotIn]
    _ = (braPair P k κ t * braFO P k κ s) *
          ((psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ) := by
        rw [braPair_mul_braFO]
    _ = braPair P k κ t *
          (braFO P k κ s * (psiRegs P k κ).op1 .ref D₀ * (psiRegs P k κ).op1 (Ireg s) E₀ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = braPair P k κ t * (midCenterOp P k κ D₀ E₀ᵀ * braFO P k κ s) := by
        rw [braFO_mul_op1_ref_slotIn]
    _ = braPair P k κ t * midCenterOp P k κ D₀ E₀ᵀ * braFO P k κ s :=
        (Matrix.mul_assoc _ _ _).symm

end LAppOrderedMassAux

/-- Pointwise form of `[L11]`: for every `θ` and all L2-operator contractions `D₀, E₀`,
`∑_{s,t} ‖Γ_{st} (D₀)_R (E₀)_{O_t} ψ_π θ‖² ≤ CW_raw ‖ψ_π θ‖² + 202 n^8 (1/2)^(32 n + 1)`. -/
theorem W_le_raw (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2 ≤
      CW_raw * ∑ ω : PsiCfg P k (TC.Dat k),
          ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ ω‖ ^ 2 +
        202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  set aP : ℕ := jointRow (2 ^ k) (effMB LP)
  set GP_env := (envJointSites P k (TC.Dat k)).sectorProj false aP (slotSet P π)
  set GP_psi := liftEnv P k (TC.Dat k) GP_env
  set GP_mid := midJointSectorProj P k (TC.Dat k) aP (slotSet P π)
  set C := midCenterOp P k (TC.Dat k) D₀ E₀ᵀ
  have hET : ‖E₀ᵀ‖ ≤ 1 := (LAppOrderedMassAux.norm_transpose_le E₀).trans hE
  have hsplit : ∀ s ∈ slotSet P (!π), ∀ t ∈ slotSet P π, ∀ ω'' : RestCfg P k (TC.Dat k),
      ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω''‖ ^ 2 ≤
        2 * ‖(braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 +
        2 * ‖(braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v)))) ω''‖ ^ 2 := by
    intro s hs t ht ω''
    have hs_not : s ∉ slotSet P π := fun hs' =>
      ne_of_mem_slotSet_ne (Bool.not_ne_self π) hs hs' rfl
    have hfac : Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v)) =
        (braPair P k (TC.Dat k) t * C * braFO P k (TC.Dat k) s) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, LAppOrderedMassAux.Γ_op1_ref_Oreg_eq]
    have hv : v = GP_psi *ᵥ v + (1 - GP_psi) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have htyp : (braPair P k (TC.Dat k) t * C * braFO P k (TC.Dat k) s) *ᵥ (GP_psi *ᵥ v) =
        braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
      have h1 : braFO P k (TC.Dat k) s *ᵥ (GP_psi *ᵥ v) =
          GP_mid *ᵥ (braFO P k (TC.Dat k) s *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, braFO_mul_liftEnv_joint P hs_not, ← Matrix.mulVec_mulVec]
      have h2 : C *ᵥ (GP_mid *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) =
          GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) := by
        rw [Matrix.mulVec_mulVec,
          (midCenterOp_commute_midJointSectorProj P D₀ E₀ᵀ aP (slotSet P π)).eq,
          ← Matrix.mulVec_mulVec]
      calc (braPair P k (TC.Dat k) t * C * braFO P k (TC.Dat k) s) *ᵥ (GP_psi *ᵥ v)
          = braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ (GP_psi *ᵥ v))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (GP_mid *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
            rw [h1]
        _ = braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
            rw [h2]
    have hatyp : (braPair P k (TC.Dat k) t * C * braFO P k (TC.Dat k) s) *ᵥ ((1 - GP_psi) *ᵥ v) =
        braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hfac]
    conv_lhs => rw [hv, Matrix.mulVec_add, htyp, hatyp, Pi.add_apply]
    exact LAppOrderedMassAux.norm_add_sq_le _ _
  have htyp_le : ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
      ‖(braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 ≤
      3300 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
        100 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
    calc ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2
        ≤ ∑ s ∈ slotSet P (!π),
            (1 + (aP : ℝ) / (4 : ℝ) ^ k) *
              ∑ ω' : MidCfg P k (TC.Dat k), ‖(C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => sum_normSq_braPair_sector_le P hPB (slotSet P π) aP _
      _ ≤ ∑ s ∈ slotSet P (!π),
            50 * ∑ ω' : MidCfg P k (TC.Dat k), ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => mul_le_mul (one_add_jointRow_effMB_div_le LP)
            (normSq_midCenterOp_mulVec_le P hD hET _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = 50 * ∑ s ∈ slotSet P (!π),
            ∑ ω' : MidCfg P k (TC.Dat k), ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 50 * (66 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
            2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) :=
          mul_le_mul_of_nonneg_left (sum_normSq_braFO_le P hPB LP S hCount π θ) (by norm_num)
      _ = 3300 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
            100 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring
  have hatyp_le : ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
      ‖(braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v)))) ω''‖ ^ 2 ≤
      ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
    calc ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v)))) ω''‖ ^ 2
        ≤ ∑ _s ∈ slotSet P (!π), ∑ _t ∈ slotSet P π,
            ∑ ω : PsiCfg P k (TC.Dat k), ‖((1 - GP_psi) *ᵥ v) ω‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
            (normSq_braPair_mulVec_le P t _).trans
              ((normSq_midCenterOp_mulVec_le P hD hET _).trans
                (normSq_braFO_mulVec_le P s _))
      _ = ((slotSet P (!π)).card : ℝ) * ((slotSet P π).card : ℝ) *
            ∑ ω : PsiCfg P k (TC.Dat k), ‖((1 - GP_psi) *ᵥ v) ω‖ ^ 2 := by
          simp [mul_assoc]
      _ ≤ (((2 : ℝ) ^ k) ^ 4 * ((2 : ℝ) ^ k) ^ 4) * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) :=
          mul_le_mul
            (mul_le_mul (card_slotSet_le_pow4 P LP hCount (!π))
              (card_slotSet_le_pow4 P LP hCount π) (by positivity) (by positivity))
            (normSq_one_sub_jointSector_ψ_le P LP S hCount π θ)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring
  have hpow48 : ((2 : ℝ) ^ k) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 8 :=
    pow_le_pow_right₀ (by linarith [LP.two_le_n]) (by norm_num)
  have htail_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by positivity
  calc ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω'‖ ^ 2
      ≤ ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
          (2 * ‖(braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 +
           2 * ‖(braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v)))) ω''‖ ^ 2) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht =>
          Finset.sum_le_sum fun ω'' _ => hsplit s hs t ht ω''
    _ = 2 * ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ (GP_mid *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 +
        2 * ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ (C *ᵥ (braFO P k (TC.Dat k) s *ᵥ ((1 - GP_psi) *ᵥ v)))) ω''‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (3300 * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
          100 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) +
        2 * (((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by linarith
    _ ≤ CW_raw * ∑ ω : PsiCfg P k (TC.Dat k), ‖v ω‖ ^ 2 +
        202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
        rw [CW_raw_eq]; nlinarith

/-- **Plan `W_le`** (`[L11]`): for every order `π` and all pointwise L2-operator contractions
`D_op, E_op`,
`𝔼 ∑_{s,t} ‖Γ_{st} (D_op θ)_R (E_op θ)_{O_t} ψ_π θ‖² ≤ C_W π_{last(π)}`. -/
theorem W_le [NeZero D] (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hn : nOrd cs ≤ 2 ^ k)
    {ε : ℝ} (π : Bool)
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
    (hD : ∀ θ, ‖D_op θ‖ ≤ 1) (hE : ∀ θ, ‖E_op θ‖ ≤ 1) :
    ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
        ∂LC.mu1 k (TC.Dat k) ≤
      CW * LP.pi (if π then LP.β else LP.c) := by
  set f : LC.Theta1 k (TC.Dat k) → ℝ := fun θ =>
    ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
      ‖(Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
  have hpi_pos : 0 ≤ LP.pi (if π then LP.β else LP.c) :=
    (LP.pi_pos (by cases π <;> [exact LP.c_pos; exact LP.β_pos])).le
  by_cases hInt : Integrable f (LC.mu1 k (TC.Dat k))
  · have hbound : ∀ θ : LC.Theta1 k (TC.Dat k), f θ ≤ CW * LP.pi (if π then LP.β else LP.c) := by
      intro θ
      have h1 := W_le_raw P hPB LP S hCount π θ (hD θ) (hE θ)
      have h2 := ord_path0_mass_le P LP S π θ (hε θ)
      have htail := tail_atypical_le_δ hn
      have hδ : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
        LP.δ_div_N_le_pi (by cases π <;> simp)
      rw [CW_eq]
      rw [CW_raw_eq] at h1
      linarith
    calc ∫ θ, f θ ∂LC.mu1 k (TC.Dat k)
        ≤ ∫ _θ, CW * LP.pi (if π then LP.β else LP.c) ∂LC.mu1 k (TC.Dat k) :=
          MeasureTheory.integral_mono hInt (integrable_const _) hbound
      _ = CW * LP.pi (if π then LP.β else LP.c) := by simp
  · rw [MeasureTheory.integral_undef hInt]
    exact mul_nonneg CW_pos.le hpi_pos

/-- Wrapper for `W_le` from `P.ErrLE ε` (R21). -/
theorem W_le_of_errLE [NeZero D] (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hn : nOrd cs ≤ 2 ^ k)
    {ε : ℝ} (hP : P.ErrLE ε) (π : Bool) (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c))
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hD : ∀ θ, ‖D_op θ‖ ≤ 1) (hE : ∀ θ, ‖E_op θ‖ ≤ 1) :
    ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
        ∂LC.mu1 k (TC.Dat k) ≤
      CW * LP.pi (if π then LP.β else LP.c) :=
  W_le P hPB LP S hCount hn π (fun _ => hP _ _ _ _) hε_le D_op E_op hD hE

end WBounds

/-! ### Abstract chronology split and low-range ordered mass (`[L12]`, shared `[X2b]`) -/

section OrderedMass

/-- **Plan `ordered_mass_of_overlap`** (shared by `[L12]` and the fixed-error claim `[X2b]` in
`LAppFixedWeights`, TD-35): given an overlap `a ≤ Re 𝔼 ∑_{s ∈ S₁, t ∈ S₂} ⟨X_{st}, Y_{st}⟩` and
total squared-norm bounds `C₁, C₂ > 0` on the two sides, splitting by `ord s t` forces either
`a² / (4 C₂) ≤ 𝔼 ∑_{¬ ord s t} ‖X_{st}‖²` or `a² / (4 C₁) ≤ 𝔼 ∑_{ord s t} ‖Y_{st}‖²`. -/
theorem ordered_mass_of_overlap {Θ ι₁ ι₂ α : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [Fintype α] (S₁ : Finset ι₁) (S₂ : Finset ι₂) (ord : ι₁ → ι₂ → Prop) [DecidableRel ord]
    (X Y : Θ → ι₁ → ι₂ → α → ℂ) {a C₁ C₂ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hX_int : ∀ s ∈ S₁, ∀ t ∈ S₂, Integrable (fun θ => ∑ ω, ‖X θ s t ω‖ ^ 2) μ)
    (hY_int : ∀ s ∈ S₁, ∀ t ∈ S₂, Integrable (fun θ => ∑ ω, ‖Y θ s t ω‖ ^ 2) μ)
    (hXY_int : ∀ s ∈ S₁, ∀ t ∈ S₂, Integrable (fun θ => star (X θ s t) ⬝ᵥ Y θ s t) μ)
    (hoverlap : a ≤ (∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t ∂μ).re)
    (hX_le : ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2 ∂μ ≤ C₁)
    (hY_le : ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2 ∂μ ≤ C₂) :
    a ^ 2 / (4 * C₂) ≤
        ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2) ∂μ ∨
      a ^ 2 / (4 * C₁) ≤
        ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0) ∂μ := by
  set W₁ : ℝ := ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2) ∂μ
  set W₂ : ℝ := ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0) ∂μ
  have hW₁_nn : 0 ≤ W₁ := integral_nonneg fun θ => Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun t _ => by split_ifs; exact le_rfl; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW₂_nn : 0 ≤ W₂ := integral_nonneg fun θ => Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun t _ => by split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hlt1, hlt2⟩ := hcontra
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := le_antisymm (not_lt.mp h) ha
    rw [ha0] at hlt1; simp at hlt1; linarith
  set r₁ : ℝ := 2 * C₂ / a
  set r₂ : ℝ := 2 * C₁ / a
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hre_dot : ∀ (u v : α → ℂ) {r : ℝ}, 0 < r →
      (star u ⬝ᵥ v).re ≤ (r * ∑ ω, ‖u ω‖ ^ 2 + r⁻¹ * ∑ ω, ‖v ω‖ ^ 2) / 2 := by
    intro u v r hr
    rw [dotProduct, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 : (star u ω * v ω).re ≤ ‖u ω‖ * ‖v ω‖ := by
      rw [Pi.star_apply]
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have h2 : 0 ≤ (r * ‖u ω‖ - ‖v ω‖) ^ 2 := sq_nonneg _
    have h3 : ‖u ω‖ * ‖v ω‖ ≤ (r * ‖u ω‖ ^ 2 + r⁻¹ * ‖v ω‖ ^ 2) / 2 := by
      have heq : r * (r * ‖u ω‖ ^ 2 + r⁻¹ * ‖v ω‖ ^ 2) = r ^ 2 * ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 := by
        field_simp [hr.ne']
      exact le_of_mul_le_mul_left (by nlinarith : r * (‖u ω‖ * ‖v ω‖) ≤
        r * ((r * ‖u ω‖ ^ 2 + r⁻¹ * ‖v ω‖ ^ 2) / 2)) hr
    linarith
  have hpt : ∀ θ : Θ,
      (∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t).re ≤
        (r₁ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2)) +
         r₁⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2)) / 2 +
        (r₂⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2) +
         r₂ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0))) / 2 := by
    intro θ
    rw [Complex.re_sum]
    calc ∑ s ∈ S₁, (∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t).re
        = ∑ s ∈ S₁, ∑ t ∈ S₂, (star (X θ s t) ⬝ᵥ Y θ s t).re :=
          Finset.sum_congr rfl fun _ _ => Complex.re_sum _ _
      _ ≤ ∑ s ∈ S₁, ∑ t ∈ S₂,
            ((r₁ * (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2) +
              r₁⁻¹ * ∑ ω, ‖Y θ s t ω‖ ^ 2) / 2 +
             (r₂⁻¹ * ∑ ω, ‖X θ s t ω‖ ^ 2 +
              r₂ * (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0)) / 2) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
          have hXnn : 0 ≤ ∑ ω, ‖X θ s t ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hYnn : 0 ≤ ∑ ω, ‖Y θ s t ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          by_cases ho : ord s t
          · rw [if_pos ho, if_pos ho]
            have h := hre_dot (X θ s t) (Y θ s t) (inv_pos.mpr hr₂)
            rw [inv_inv] at h
            have hpos : 0 ≤ (r₁ * 0 + r₁⁻¹ * ∑ ω, ‖Y θ s t ω‖ ^ 2) / 2 := by positivity
            linarith
          · rw [if_neg ho, if_neg ho]
            have h := hre_dot (X θ s t) (Y θ s t) hr₁
            have hpos : 0 ≤ (r₂⁻¹ * ∑ ω, ‖X θ s t ω‖ ^ 2 + r₂ * 0) / 2 := by positivity
            linarith
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hXY_sum_int : Integrable (fun θ => ∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t) μ :=
    integrable_finsetSum S₁ fun s hs => integrable_finsetSum S₂ fun t ht => hXY_int s hs t ht
  have hX_sum_int : Integrable (fun θ => ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2) μ :=
    integrable_finsetSum S₁ fun s hs => integrable_finsetSum S₂ fun t ht => hX_int s hs t ht
  have hY_sum_int : Integrable (fun θ => ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2) μ :=
    integrable_finsetSum S₁ fun s hs => integrable_finsetSum S₂ fun t ht => hY_int s hs t ht
  have hW₁_int : Integrable (fun θ => ∑ s ∈ S₁, ∑ t ∈ S₂,
      (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2)) μ :=
    integrable_finsetSum S₁ fun s hs => integrable_finsetSum S₂ fun t ht => by
      by_cases ho : ord s t
      · simp_rw [if_pos ho]; exact integrable_zero _ _ _
      · simp_rw [if_neg ho]; exact hX_int s hs t ht
  have hW₂_int : Integrable (fun θ => ∑ s ∈ S₁, ∑ t ∈ S₂,
      (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0)) μ :=
    integrable_finsetSum S₁ fun s hs => integrable_finsetSum S₂ fun t ht => by
      by_cases ho : ord s t
      · simp_rw [if_pos ho]; exact hY_int s hs t ht
      · simp_rw [if_neg ho]; exact integrable_zero _ _ _
  have hre_int : (∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t ∂μ).re =
      ∫ θ, (∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t).re ∂μ := by
    simpa using (Complex.reCLM.integral_comp_comm hXY_sum_int).symm
  have hR1_int : Integrable (fun θ =>
      (r₁ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2)) +
       r₁⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2)) / 2) μ :=
    ((hW₁_int.const_mul r₁).add (hY_sum_int.const_mul r₁⁻¹)).div_const 2
  have hR2_int : Integrable (fun θ =>
      (r₂⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2) +
       r₂ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0))) / 2) μ :=
    ((hX_sum_int.const_mul r₂⁻¹).add (hW₂_int.const_mul r₂)).div_const 2
  have hR_int : Integrable (fun θ =>
      (r₁ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2)) +
       r₁⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2)) / 2 +
      (r₂⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2) +
       r₂ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0))) / 2) μ :=
    hR1_int.add hR2_int
  have hXY_re_int : Integrable (fun θ => (∑ s ∈ S₁, ∑ t ∈ S₂, star (X θ s t) ⬝ᵥ Y θ s t).re) μ :=
    Complex.reCLM.integrable_comp hXY_sum_int
  have hint_le := MeasureTheory.integral_mono hXY_re_int hR_int hpt
  have hR_eval : (∫ θ,
      (r₁ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2)) +
       r₁⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2)) / 2 +
      (r₂⁻¹ * (∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2) +
       r₂ * (∑ s ∈ S₁, ∑ t ∈ S₂, (if ord s t then ∑ ω, ‖Y θ s t ω‖ ^ 2 else 0))) / 2 ∂μ) =
      (r₁ * W₁ + r₁⁻¹ * ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2 ∂μ) / 2 +
      (r₂⁻¹ * ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2 ∂μ + r₂ * W₂) / 2 := by
    rw [MeasureTheory.integral_add hR1_int hR2_int, integral_div, integral_div,
      MeasureTheory.integral_add (hW₁_int.const_mul r₁) (hY_sum_int.const_mul r₁⁻¹),
      MeasureTheory.integral_add (hX_sum_int.const_mul r₂⁻¹) (hW₂_int.const_mul r₂),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [← hre_int, hR_eval] at hint_le
  have hterm1 : (r₁ * W₁ + r₁⁻¹ * C₂) / 2 < a / 2 := by
    have hinv : r₁⁻¹ * C₂ = a / 2 := by simp only [r₁]; field_simp [ha_pos.ne', hC₂.ne']
    have hmul : r₁ * W₁ < a / 2 := by
      have : r₁ * W₁ < r₁ * (a ^ 2 / (4 * C₂)) := mul_lt_mul_of_pos_left hlt1 hr₁
      have heq : r₁ * (a ^ 2 / (4 * C₂)) = a / 2 := by
        simp only [r₁]; field_simp [ha_pos.ne', hC₂.ne']; ring
      linarith
    linarith
  have hterm2 : (r₂⁻¹ * C₁ + r₂ * W₂) / 2 < a / 2 := by
    have hinv : r₂⁻¹ * C₁ = a / 2 := by simp only [r₂]; field_simp [ha_pos.ne', hC₁.ne']
    have hmul : r₂ * W₂ < a / 2 := by
      have : r₂ * W₂ < r₂ * (a ^ 2 / (4 * C₁)) := mul_lt_mul_of_pos_left hlt2 hr₂
      have heq : r₂ * (a ^ 2 / (4 * C₁)) = a / 2 := by
        simp only [r₂]; field_simp [ha_pos.ne', hC₁.ne']; ring
      linarith
    linarith
  have hrhs1 : r₁⁻¹ * ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖Y θ s t ω‖ ^ 2 ∂μ ≤ r₁⁻¹ * C₂ :=
    mul_le_mul_of_nonneg_left hY_le (inv_pos.mpr hr₁).le
  have hrhs2 : r₂⁻¹ * ∫ θ, ∑ s ∈ S₁, ∑ t ∈ S₂, ∑ ω, ‖X θ s t ω‖ ^ 2 ∂μ ≤ r₂⁻¹ * C₁ :=
    mul_le_mul_of_nonneg_left hX_le (inv_pos.mpr hr₂).le
  linarith

/-- **Plan `ordered_mass`** (`[L12]`, `eq:orderedmass`): for `4 C_s⁴ γ² ≤ 1/64`, `nOrd cs ≤ 2^k`
and `ε ≤ c₀ * LP.score`, there is an order `π` (returning box `!π`, outward box `π`, without
relabeling `P`) with `(D_op, E_op) = (D_Y, 1)` (if `π = true`) or `(D_X, D_Z)` (if `π = false`)
such that `c₂ * π_{last(π)} ≤ 𝔼 ∑_{s < t} ‖Γ_{st} (D_op θ)_R (E_op θ)_{O_t} ψ_π θ‖²`. -/
theorem ordered_mass {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64) (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ}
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
      c2Ord * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            ∑ ω' : RestCfg P k (TC.Dat k),
              ‖(Γ P k (TC.Dat k) s t *ᵥ
                ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
                  ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
           else 0) ∂LC.mu1 k (TC.Dat k) := by
  have hCsγ : Cs * cs.γ ≤ 1 / 2 := Cs_mul_γ_le_half_of_sq hγ
  have hγ_half : cs.γ ≤ 1 / 2 := by nlinarith [one_le_Cs, cs.γ_pos]
  have hsc_pos : 0 < LP.score := by
    rw [TC.LowParams.score]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
      (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
  have hε_min : ε ≤ min (LP.pi LP.β) (LP.pi LP.c) :=
    (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
  have hsc_ge := re_integral_psiScore_ge P LP S hε
  have hshort := re_seqTerm_shortest_ge_full P hPB LP S hCount hCsγ (nLong_le_nOrd cs |>.trans hn)
    hε_min (fun θ => ord_path0_mass_le P LP S false θ (hε θ))
    (fun θ => ord_path0_mass_le P LP S true θ (hε θ))
  have hpow20 := inv_pow20_le_score_div_64 LP hn
  have hseq_lb : LP.score / 16 ≤
      (seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) [.fwdA, .revB]).re := by
    rw [c0Ord_eq] at hsmall
    nlinarith
  let X : LC.Theta1 k (TC.Dat k) → Fin P.L → Fin P.L → RestCfg P k (TC.Dat k) → ℂ :=
    fun θ s t => Γ P k (TC.Dat k) t s *ᵥ
      ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Xh) *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ))
  let Y : LC.Theta1 k (TC.Dat k) → Fin P.L → Fin P.L → RestCfg P k (TC.Dat k) → ℂ :=
    fun θ s t => Γ P k (TC.Dat k) s t *ᵥ
      ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ)
  have hY_eq : ∀ θ s t, Y θ s t =
      Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (1 : CMatrix (TC.Dat k)) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ)) := by
    intro θ s t
    change Γ P k (TC.Dat k) s t *ᵥ ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ _) = _
    simp only [Matrix.mulVec_mulVec]
    congr 1
    symm
    rw [LAppOrderedMassAux.op1_ref_commute_slotOut, ← Matrix.mul_assoc, Γ_mul_op1_slotOut_one]
  have hcard : ((2 ^ k : ℝ) / Fintype.card (TC.Dat k)) ^ 3 = 1 := by
    simp [TC.Dat]
  have hfull := re_seqTerm_shortest_full P (κ := TC.Dat k) S (LP.p LP.β) (LP.η LP.β)
    (LP.p LP.c) (LP.η LP.c) LP.r
  rw [hcard, mul_one] at hfull
  have hηβ0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηc0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  have hηβ1 : LP.η LP.β ≤ 1 / 2 := (η_le_γ LP LP.one_le_β).trans hγ_half
  have hηc1 : LP.η LP.c ≤ 1 / 2 := (η_le_γ LP LP.one_le_c).trans hγ_half
  have hcsβ_pos : 0 < changeScale (LP.η LP.β) := by
    rw [changeScale]; exact div_pos (LP.η_pos LP.β_pos) (by linarith)
  have hcsc_pos : 0 < changeScale (LP.η LP.c) := by
    rw [changeScale]; exact div_pos (LP.η_pos LP.c_pos) (by linarith)
  have hcs_prod_le : changeScale (LP.η LP.β) * changeScale (LP.η LP.c) ≤
      4 * (LP.η LP.β * LP.η LP.c) := by
    have h1 := changeScale_le_two_mul hηβ0 hηβ1
    have h2 := changeScale_le_two_mul hηc0 hηc1
    nlinarith
  have hoverlap : Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64 ≤
      (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
        ∂LC.mu1 k (TC.Dat k)).re := by
    have hI_pos : 0 ≤ (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
        ∂LC.mu1 k (TC.Dat k)).re := by
      have : 0 < changeScale (LP.η LP.β) * changeScale (LP.η LP.c) *
          (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
            ∂LC.mu1 k (TC.Dat k)).re := by linarith
      exact (pos_of_mul_pos_right this (mul_pos hcsβ_pos hcsc_pos).le).le
    have hbound : LP.score / 16 ≤ 4 * (LP.η LP.β * LP.η LP.c) *
        (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
          ∂LC.mu1 k (TC.Dat k)).re := by
      have h1 := mul_le_mul_of_nonneg_right hcs_prod_le hI_pos
      linarith
    rw [TC.LowParams.score] at hbound
    have hpos_η : 0 < LP.η LP.β * LP.η LP.c := mul_pos (LP.η_pos LP.β_pos) (LP.η_pos LP.c_pos)
    nlinarith
  have hcont_mulVec : ∀ {α β : Type} [Fintype α] [Fintype β]
      {M : LC.Theta1 k (TC.Dat k) → Matrix α β ℂ} {v : LC.Theta1 k (TC.Dat k) → β → ℂ},
      Continuous M → Continuous v → Continuous fun θ => M θ *ᵥ v θ := by
    intro α β _ _ M v hM hv
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul
      ((continuous_apply j).comp hv)
  have hcont_op1 : ∀ (r : TC.Addr P.L) {M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k)},
      Continuous M → Continuous fun θ => (psiRegs P k (TC.Dat k)).op1 r (M θ) := by
    intro r M hM
    refine continuous_pi fun ω₁ => continuous_pi fun ω₂ => ?_
    simp only [TC.Regs.op1, TC.Lens.op_apply]
    cases ((psiRegs P k (TC.Dat k)).lens r).link ω₁ ω₂ with
    | none => exact continuous_const
    | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
  have hcont_Xh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Xh :=
    TC.continuous_defect.comp (continuous_fst.comp continuous_fst)
  have hcont_Yh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Yh :=
    TC.continuous_defect.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hcont_Zh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Zh :=
    TC.continuous_defect.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hcont_X : ∀ s t, Continuous fun θ => X θ s t := fun s t =>
    hcont_mulVec continuous_const (hcont_mulVec (hcont_op1 .ref hcont_Xh)
      (hcont_mulVec (hcont_op1 (Oreg s) hcont_Zh) (continuous_ψ P S _ _ _ _ _ false)))
  have hcont_Y : ∀ s t, Continuous fun θ => Y θ s t := fun s t =>
    hcont_mulVec continuous_const (hcont_mulVec (hcont_op1 .ref hcont_Yh)
      (continuous_ψ P S _ _ _ _ _ true))
  have hX_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => ∑ ω, ‖X θ s t ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp (hcont_X s t)).norm.pow 2)
  have hY_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => ∑ ω, ‖Y θ s t ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp (hcont_Y s t)).norm.pow 2)
  have hXY_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => star (X θ s t) ⬝ᵥ Y θ s t) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ =>
        ((continuous_apply ω).comp (hcont_X s t)).star.mul ((continuous_apply ω).comp (hcont_Y s t)))
  have hX_le : ∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖X θ s t ω‖ ^ 2
      ∂LC.mu1 k (TC.Dat k) ≤ CW * LP.pi LP.c := by
    have hswap : (fun θ => ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖X θ s t ω‖ ^ 2) =
        fun θ => ∑ t ∈ slotSet P (!false), ∑ s ∈ slotSet P false, ∑ ω, ‖X θ s t ω‖ ^ 2 := by
      funext θ; exact Finset.sum_comm
    rw [hswap]
    exact W_le P hPB LP S hCount hn false hε (hε_min.trans (min_le_right _ _))
      (fun θ => TC.defect θ.Xh) (fun θ => TC.defect θ.Zh)
      (fun θ => TC.norm_defect_le θ.Xh) (fun θ => TC.norm_defect_le θ.Zh)
  have hY_le : ∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖Y θ s t ω‖ ^ 2
      ∂LC.mu1 k (TC.Dat k) ≤ CW * LP.pi LP.β := by
    simp_rw [hY_eq]
    exact W_le P hPB LP S hCount hn true hε (hε_min.trans (min_le_left _ _))
      (fun θ => TC.defect θ.Yh) (fun _ => 1)
      (fun θ => TC.norm_defect_le θ.Yh) (fun _ => LAppOrderedMassAux.norm_one_le_one_l2 k)
  have hpiβ_pos : 0 < LP.pi LP.β := LP.pi_pos LP.β_pos
  have hpic_pos : 0 < LP.pi LP.c := LP.pi_pos LP.c_pos
  have hsplit := ordered_mass_of_overlap (LC.mu1 k (TC.Dat k)) (slotsA P) (slotsB P)
    (fun s t => s < t) X Y (by positivity)
    (mul_pos CW_pos hpic_pos) (mul_pos CW_pos hpiβ_pos)
    hX_int hY_int hXY_int hoverlap hX_le hY_le
  rcases hsplit with h1 | h2
  · refine ⟨false, fun θ => TC.defect θ.Xh, fun θ => TC.defect θ.Zh,
      Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    have hlhs : (Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64) ^ 2 / (4 * (CW * LP.pi LP.β)) =
        c2Ord * LP.pi LP.c := by
      rw [div_pow, Real.sq_sqrt (mul_pos hpiβ_pos hpic_pos).le, c2Ord_eq]
      field_simp [hpiβ_pos.ne', CW_pos.ne']
    have hrhs : (fun θ => ∑ s ∈ slotsA P, ∑ t ∈ slotsB P,
          if s < t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2) =
        fun θ => ∑ t ∈ slotSet P (!false), ∑ s ∈ slotSet P false,
          if t < s then ∑ ω, ‖X θ s t ω‖ ^ 2 else 0 := by
      funext θ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ t := ne_of_mem_slotSet_ne (by decide) hs ht
      by_cases hst : s < t
      · rw [if_pos hst, if_neg (not_lt.mpr hst.le)]
      · rw [if_neg hst, if_pos (lt_of_le_of_ne (not_lt.mp hst) hne.symm)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hlhs, ← hrhs]
    exact h1
  · refine ⟨true, fun θ => TC.defect θ.Yh, fun _ => 1,
      Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    have hlhs : (Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64) ^ 2 / (4 * (CW * LP.pi LP.c)) =
        c2Ord * LP.pi LP.β := by
      rw [div_pow, Real.sq_sqrt (mul_pos hpiβ_pos hpic_pos).le, c2Ord_eq]
      field_simp [hpic_pos.ne', CW_pos.ne']
    simp only [↓reduceIte]
    rw [← hlhs]
    simpa [hY_eq] using h2

/-- Wrapper for `ordered_mass` from `P.ErrLE ε` (R21). -/
theorem ordered_mass_of_errLE {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64) (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ}
    (hP : P.ErrLE ε) (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c2Ord * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            ∑ ω' : RestCfg P k (TC.Dat k),
              ‖(Γ P k (TC.Dat k) s t *ᵥ
                ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
                  ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
           else 0) ∂LC.mu1 k (TC.Dat k) :=
  ordered_mass P hPB LP S hCount hγ hn (fun _ => hP _ _ _ _) hsmall

end OrderedMass

/-! ### Path-0 trace-distance wrappers (for exact-`6n` low-range reduction) -/

section PathZero

/-- Path-0 trace-distance error bound for a protocol `P` on a single pair of boxes `(A, B)`:
every input state `ω` on `(Fin 2 × Fin D) × R` whose target register is supported strictly on
path `.zero` of `S` has output normalized trace distance at most `ε` between `P.channel` and
`fullSwitchChannel`. Matches `V2.PathZeroAccurate` when `P.Implements T`. -/
abbrev PathZeroErrLE {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ω : State ((Fin 2 × Fin D) × R)),
    (∀ i j : (Fin 2 × Fin D) × R,
      (¬ (∃ h u, i.1.2 = S.lvl TC.Path.zero h u) ∨
       ¬ (∃ h u, j.1.2 = S.lvl TC.Path.zero h u)) →
      ω.matrix i j = 0) →
    (((P.channel A B hA hB).prod (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((fullSwitchChannel A B hA hB).prod (Channel.idChannel R)).applyState ω) ≤ ε

namespace LAppOrderedMassAux

private def pureVecOfNorm {α : Type*} [Fintype α] [DecidableEq α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : PureVector α where
  amp := ψ
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h : ψ ⬝ᵥ (fun i => star (ψ i)) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply, mul_comm]
    rw [h, LC.LCPurifiedAux.star_dotProduct_self, hψ, Complex.ofReal_one]

private theorem targetVec_eq_zero_of_not_pathZero {k D : ℕ} (S : TC.Sectors k D)
    {i : Fin D} (hi : ¬ ∃ h u, i = S.lvl TC.Path.zero h u) (r : TC.Dat k × Fin 2) :
    LC.targetVec S (i, r) = 0 := by
  rw [LC.targetVec_apply, if_neg]
  intro heq
  exact hi ⟨r.2, r.1, heq⟩

private theorem basisInput_pathZero {k D : ℕ} (S : TC.Sectors k D) (π : Bool)
    (i j : (Fin 2 × Fin D) × LC.Ref k)
    (h : ¬ (∃ h u, i.1.2 = S.lvl TC.Path.zero h u) ∨
         ¬ (∃ h u, j.1.2 = S.lvl TC.Path.zero h u)) :
    (pureVecOfNorm (LC.basisInput_norm S π)).state.matrix i j = 0 := by
  change LC.basisInput S π i * star (LC.basisInput S π j) = 0
  rcases h with hi | hj
  · have h0 : LC.basisInput S π i = 0 := by
      rcases i with ⟨⟨C, x⟩, ⟨c, r⟩⟩
      rw [LC.basisInput_apply]
      split_ifs
      · exact targetVec_eq_zero_of_not_pathZero S hi r
      · rfl
    rw [h0, zero_mul]
  · have h0 : LC.basisInput S π j = 0 := by
      rcases j with ⟨⟨C, x⟩, ⟨c, r⟩⟩
      rw [LC.basisInput_apply]
      split_ifs
      · exact targetVec_eq_zero_of_not_pathZero S hj r
      · rfl
    rw [h0, star_zero, mul_zero]

private theorem bellInput_pathZero {k D : ℕ} (S : TC.Sectors k D)
    (i j : (Fin 2 × Fin D) × LC.Ref k)
    (h : ¬ (∃ h u, i.1.2 = S.lvl TC.Path.zero h u) ∨
         ¬ (∃ h u, j.1.2 = S.lvl TC.Path.zero h u)) :
    (pureVecOfNorm (LC.bellInput_norm S)).state.matrix i j = 0 := by
  change LC.bellInput S i * star (LC.bellInput S j) = 0
  rcases h with hi | hj
  · have h0 : LC.bellInput S i = 0 := by
      rcases i with ⟨⟨C, x⟩, ⟨c, r⟩⟩
      rw [LC.bellInput_apply]
      split_ifs
      · rw [targetVec_eq_zero_of_not_pathZero S hi r, mul_zero]
      · rfl
    rw [h0, zero_mul]
  · have h0 : LC.bellInput S j = 0 := by
      rcases j with ⟨⟨C, x⟩, ⟨c, r⟩⟩
      rw [LC.bellInput_apply]
      split_ifs
      · rw [targetVec_eq_zero_of_not_pathZero S hj r, mul_zero]
      · rfl
    rw [h0, star_zero, mul_zero]

private theorem circuit1_path0_mass_le_of_pathZero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ} (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : LC.Theta1 k κ)
    (hε : PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ε) :
    ∑ ω, ‖(LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.ctrlPath0Proj S (LC.orderCtrl π)) *ᵥ
        LC.corr1W P S pA ηA pB ηB r π θ) ω‖ ^ 2 ≤
      ε + if π then r * pA else r * pB := by
  set Q := LC.ctrlPath0Proj S (LC.orderCtrl π)
  set Q' := LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) Q
  set w := LC.corr1W P S pA ηA pB ηB r π θ
  set v := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
  have hu : LC.corr1 S π θ * (LC.corr1 S π θ)ᴴ = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp (LC.corr1_mem_unitaryGroup S π θ)
    rwa [Matrix.star_eq_conjTranspose] at h0
  have hQeq : LC.corr1 S π θ * Q * (LC.corr1 S π θ)ᴴ = Q := by
    rw [LC.corr1_mul_ctrlPath0Proj, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hQ'h : Q'ᴴ = Q' := by
    rw [LC.outRefOp_conjTranspose, (LC.ctrlPath0Proj_isHermitian S (LC.orderCtrl π)).eq]
  have hQ'i : Q' * Q' = Q' := by
    rw [LC.outRefOp_mul, LC.ctrlPath0Proj_mul_self]
  have hnorm : ∑ ω, ‖(Q' *ᵥ w) ω‖ ^ 2 = (star v ⬝ᵥ (Q' *ᵥ v)).re := by
    have h1 : star (Q' *ᵥ w) ⬝ᵥ (Q' *ᵥ w) = star v ⬝ᵥ (Q' *ᵥ v) := by
      have hvw : star w ⬝ᵥ (Q' *ᵥ w) = star v ⬝ᵥ (Q' *ᵥ v) := by
        have hmat : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.corr1 S π θ) * Q' *
            (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.corr1 S π θ))ᴴ = Q' := by
          rw [LC.outRefOp_conjTranspose, LC.outRefOp_mul, LC.outRefOp_mul, hQeq]
        calc star w ⬝ᵥ (Q' *ᵥ w)
            = star v ⬝ᵥ ((LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.corr1 S π θ) * Q' *
                (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (LC.corr1 S π θ))ᴴ) *ᵥ v) := by
              simp only [w, v, LC.corr1W, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc,
                Matrix.mulVec_mulVec]
          _ = star v ⬝ᵥ (Q' *ᵥ v) := by rw [hmat]
      rw [← hvw]
      calc star (Q' *ᵥ w) ⬝ᵥ (Q' *ᵥ w)
          = (star w ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ w) := by rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Q'ᴴ *ᵥ (Q' *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star w ⬝ᵥ ((Q'ᴴ * Q') *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ (Q' *ᵥ w) := by rw [hQ'h, hQ'i]
    rw [← h1, LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  have htd := hε (LC.Ref k) (pureVecOfNorm (LC.basisInput_norm S π)).state
    (basisInput_pathZero S π)
  have hbound := LC.projector_mass_le_of_td (ψ := LC.basisInput S π)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (pureVecOfNorm (LC.basisInput_norm S π)).state rfl htd Q
    (LC.ctrlPath0Proj_isHermitian S (LC.orderCtrl π))
    (LC.ctrlPath0Proj_mul_self S (LC.orderCtrl π))
  have hid : (Q * LC.idealOut (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
      (LC.basisInput S π)).trace.re = if π then r * pA else r * pB := by
    have he := congrArg Complex.re (LC.ideal1_path0_mass S hpA hηA hpB hηB hr π θ)
    simpa only [Complex.ofReal_re] using he
  rw [hnorm]
  exact hbound.trans_eq (by rw [hid])

section ScorePathZeroAux

open scoped Matrix.Norms.L2Operator

private theorem circuitScore_close_of_pathZero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ} (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ)
    (hε : PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ))
      (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ)) ε) :
    |(LC.circuitScore P S pA ηA pB ηB r θ).re -
        r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1| ≤ 2 * ε := by
  have htd := hε (LC.Ref k) (pureVecOfNorm (LC.bellInput_norm S)).state (bellInput_pathZero S)
  have hε0 : 0 ≤ ε := (State.normalizedTraceDistance_nonneg _ _).trans htd
  set O := LC.twoSidedOp (LC.scoreTestY S θ)
  have hO : ‖O‖ ≤ 1 := by
    rw [LC.norm_twoSidedOp]
    exact LC.norm_scoreTestY_le S θ
  have hcl := LC.observable_close_of_td (ψ := LC.bellInput S)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (pureVecOfNorm (LC.bellInput_norm S)).state rfl htd O
  have hcirc : (star (LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
      (LC.bellInput S)) ⬝ᵥ
      (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O *ᵥ
        LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.bellInput S))).re =
      (LC.circuitScore P S pA ηA pB ηB r θ).re := by
    have ht := congrArg Complex.re
      (LC.twoSided P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso S (LC.scoreTestY S θ))
    rw [Complex.ofReal_re] at ht
    rw [ht, ← LC.circuitScore_eq_inner]
  have hid : (O * LC.idealOut (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
      (LC.bellInput S)).trace.re =
      r * Real.sqrt (pA * pB) * ηA * ηB * TC.blockScore θ.1 := by
    have he := congrArg Complex.re (LC.idealScore_eq_twoSided S hpA hηA hpB hηB hr θ)
    have hsc := congrArg Complex.re (LC.idealScore_eq S hpA.1 hηA.1 hpB.1 hηB.1 hr.1 θ)
    rw [Complex.ofReal_re] at he hsc
    rw [he, hsc]
  have habs : |(star (LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso
        (LC.bellInput S)) ⬝ᵥ
        (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O *ᵥ
          LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.bellInput S))).re -
      (O * LC.idealOut (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
        (LC.bellInput S)).trace.re| ≤ 2 * ‖O‖ * ε := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hcl
  rw [hcirc, hid] at habs
  exact habs.trans (by nlinarith)

end ScorePathZeroAux

end LAppOrderedMassAux

/-- Path-0 version of `ord_path0_mass_le`: requires only path-0 trace-distance accuracy `≤ ε`. -/
theorem ord_path0_mass_le_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) {ε : ℝ} (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k))
    (hε : PathZeroErrLE P S
      (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
      (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso)
      (TC.krausOf_complete (LC.boxA1_iso S
        ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩ θ))
      (TC.krausOf_complete (LC.boxB1_iso S
        ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε) :
    ∑ ω : PsiCfg P k (TC.Dat k),
        ‖ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ ω‖ ^ 2 ≤
      LP.pi (if π then LP.β else LP.c) + ε := by
  rw [normSq_ψ_eq_ctrlPath0Proj]
  have h := LAppOrderedMassAux.circuit1_path0_mass_le_of_pathZero (P := P) S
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

/-- Path-0 version of `re_integral_psiScore_ge`: requires only path-0 trace-distance accuracy
`≤ ε`. -/
theorem re_integral_psiScore_ge_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) {ε : ℝ}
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
          ⟨LP.r_pos.le, LP.r_le⟩ θ)) ε) :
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
  set c := LP.r * Real.sqrt (LP.p LP.β * LP.p LP.c) * LP.η LP.β * LP.η LP.c
  have hpt : ∀ θ : LC.Theta1 k (TC.Dat k),
      c * TC.blockScore θ.1 - 2 * ε ≤
        (LC.circuitScore P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ).re :=
    fun θ => by
      have h := LAppOrderedMassAux.circuitScore_close_of_pathZero (P := P) S
        ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
        ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        ⟨LP.r_pos.le, LP.r_le⟩ θ (hε θ)
      linarith [(abs_sub_le_iff.mp h).2]
  have hintL : Integrable (fun θ : LC.Theta1 k (TC.Dat k) => c * TC.blockScore θ.1 - 2 * ε)
      (LC.mu1 k (TC.Dat k)) :=
    ((TC.integrable_blockScore_comp (μ := LC.mu1 k (TC.Dat k))
      MeasureTheory.measurePreserving_fst).const_mul c).sub (integrable_const (2 * ε))
  have hmono := MeasureTheory.integral_mono hintL
    (LC.integrable_circuitScore_re P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r) hpt
  rw [MeasureTheory.integral_sub
      ((TC.integrable_blockScore_comp (μ := LC.mu1 k (TC.Dat k))
        MeasureTheory.measurePreserving_fst).const_mul c)
      (integrable_const (2 * ε)),
    MeasureTheory.integral_const_mul,
    TC.integral_blockScore_comp (μ := LC.mu1 k (TC.Dat k)) MeasureTheory.measurePreserving_fst,
    MeasureTheory.integral_const] at hmono
  have h1 := TC.blockRatio_cube_of_card_eq (ι := TC.Dat k) (κ := TC.Dat k) rfl
  simp only [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, probReal_univ, one_smul] at h1 hmono
  have hsc : c = LP.score := by
    unfold TC.LowParams.score TC.LowParams.pi
    have heq' : LP.r * LP.p LP.β * (LP.r * LP.p LP.c) =
        (LP.r * LP.r) * (LP.p LP.β * LP.p LP.c) := by ring
    rw [heq', Real.sqrt_mul (mul_self_nonneg LP.r), Real.sqrt_mul_self LP.r_pos.le]
  rw [h1, hsc] at hmono
  linarith

/-- Path-0 version of `sum_normSq_braFO_le_pi`. -/
theorem sum_normSq_braFO_le_pi_of_pathZero {D k : ℕ}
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
    (hε_le : ε ≤ LP.pi (if π then LP.β else LP.c)) :
    ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
        ‖(braFO P k (TC.Dat k) s *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2 ≤
      133 * LP.pi (if π then LP.β else LP.c) := by
  have h1 := sum_normSq_braFO_le P hPB LP S hCount π θ
  have h2 := ord_path0_mass_le_of_pathZero P LP S π θ hε
  have htail : 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ cs.δ / (4 : ℝ) ^ k := by
    have hn1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by linarith [LP.two_le_n]
    have hpow4 : ((2 : ℝ) ^ k) ^ 4 ≤ ((2 : ℝ) ^ k) ^ 8 :=
      pow_le_pow_right₀ hn1 (by norm_num)
    exact (by gcongr; norm_num : 2 * ((2 : ℝ) ^ k) ^ 4 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤
      202 * ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)).trans (tail_atypical_le_δ hn)
  have hδ : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
    LP.δ_div_N_le_pi (by cases π <;> simp)
  linarith

section WBoundsPathZero

open scoped Matrix.Norms.L2Operator

/-- Path-0 version of `W_le`. -/
theorem W_le_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound) {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB)
    (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ} (π : Bool)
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
    (hD : ∀ θ, ‖D_op θ‖ ≤ 1) (hE : ∀ θ, ‖E_op θ‖ ≤ 1) :
    ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
        ∂LC.mu1 k (TC.Dat k) ≤
      CW * LP.pi (if π then LP.β else LP.c) := by
  set f : LC.Theta1 k (TC.Dat k) → ℝ := fun θ =>
    ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω' : RestCfg P k (TC.Dat k),
      ‖(Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
  have hpi_pos : 0 ≤ LP.pi (if π then LP.β else LP.c) :=
    (LP.pi_pos (by cases π <;> [exact LP.c_pos; exact LP.β_pos])).le
  by_cases hInt : Integrable f (LC.mu1 k (TC.Dat k))
  · have hbound : ∀ θ : LC.Theta1 k (TC.Dat k), f θ ≤ CW * LP.pi (if π then LP.β else LP.c) := by
      intro θ
      have h1 := W_le_raw P hPB LP S hCount π θ (hD θ) (hE θ)
      have h2 := ord_path0_mass_le_of_pathZero P LP S π θ (hε θ)
      have htail := tail_atypical_le_δ hn
      have hδ : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
        LP.δ_div_N_le_pi (by cases π <;> simp)
      rw [CW_eq]
      rw [CW_raw_eq] at h1
      linarith
    calc ∫ θ, f θ ∂LC.mu1 k (TC.Dat k)
        ≤ ∫ _θ, CW * LP.pi (if π then LP.β else LP.c) ∂LC.mu1 k (TC.Dat k) :=
          MeasureTheory.integral_mono hInt (integrable_const _) hbound
      _ = CW * LP.pi (if π then LP.β else LP.c) := by simp
  · rw [MeasureTheory.integral_undef hInt]
    exact mul_nonneg CW_pos.le hpi_pos

end WBoundsPathZero

/-- Path-0 version of `ordered_mass`: requires only path-0 trace-distance accuracy `≤ ε` on the
regime-1 family. -/
theorem ordered_mass_of_pathZero {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64) (hn : nOrd cs ≤ 2 ^ k) {ε : ℝ}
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
      c2Ord * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            ∑ ω' : RestCfg P k (TC.Dat k),
              ‖(Γ P k (TC.Dat k) s t *ᵥ
                ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
                  ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω'‖ ^ 2
           else 0) ∂LC.mu1 k (TC.Dat k) := by
  have hCsγ : Cs * cs.γ ≤ 1 / 2 := Cs_mul_γ_le_half_of_sq hγ
  have hγ_half : cs.γ ≤ 1 / 2 := by nlinarith [one_le_Cs, cs.γ_pos]
  have hsc_pos : 0 < LP.score := by
    rw [TC.LowParams.score]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
      (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
  have hε_min : ε ≤ min (LP.pi LP.β) (LP.pi LP.c) :=
    (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
  have hsc_ge := re_integral_psiScore_ge_of_pathZero P LP S hε
  have hshort := re_seqTerm_shortest_ge_full P hPB LP S hCount hCsγ (nLong_le_nOrd cs |>.trans hn)
    hε_min (fun θ => ord_path0_mass_le_of_pathZero P LP S false θ (hε θ))
    (fun θ => ord_path0_mass_le_of_pathZero P LP S true θ (hε θ))
  have hpow20 := inv_pow20_le_score_div_64 LP hn
  have hseq_lb : LP.score / 16 ≤
      (seqTerm P (TC.Dat k) S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r
        (fun _ => .full) [.fwdA, .revB]).re := by
    rw [c0Ord_eq] at hsmall
    nlinarith
  let X : LC.Theta1 k (TC.Dat k) → Fin P.L → Fin P.L → RestCfg P k (TC.Dat k) → ℂ :=
    fun θ s t => Γ P k (TC.Dat k) t s *ᵥ
      ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Xh) *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 (Oreg s) (TC.defect θ.Zh) *ᵥ
          ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r false θ))
  let Y : LC.Theta1 k (TC.Dat k) → Fin P.L → Fin P.L → RestCfg P k (TC.Dat k) → ℂ :=
    fun θ s t => Γ P k (TC.Dat k) s t *ᵥ
      ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ
        ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ)
  have hY_eq : ∀ θ s t, Y θ s t =
      Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (1 : CMatrix (TC.Dat k)) *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r true θ)) := by
    intro θ s t
    change Γ P k (TC.Dat k) s t *ᵥ ((psiRegs P k (TC.Dat k)).op1 .ref (TC.defect θ.Yh) *ᵥ _) = _
    simp only [Matrix.mulVec_mulVec]
    congr 1
    symm
    rw [LAppOrderedMassAux.op1_ref_commute_slotOut, ← Matrix.mul_assoc, Γ_mul_op1_slotOut_one]
  have hcard : ((2 ^ k : ℝ) / Fintype.card (TC.Dat k)) ^ 3 = 1 := by
    simp [TC.Dat]
  have hfull := re_seqTerm_shortest_full P (κ := TC.Dat k) S (LP.p LP.β) (LP.η LP.β)
    (LP.p LP.c) (LP.η LP.c) LP.r
  rw [hcard, mul_one] at hfull
  have hηβ0 : 0 ≤ LP.η LP.β := (LP.η_pos LP.β_pos).le
  have hηc0 : 0 ≤ LP.η LP.c := (LP.η_pos LP.c_pos).le
  have hηβ1 : LP.η LP.β ≤ 1 / 2 := (η_le_γ LP LP.one_le_β).trans hγ_half
  have hηc1 : LP.η LP.c ≤ 1 / 2 := (η_le_γ LP LP.one_le_c).trans hγ_half
  have hcsβ_pos : 0 < changeScale (LP.η LP.β) := by
    rw [changeScale]; exact div_pos (LP.η_pos LP.β_pos) (by linarith)
  have hcsc_pos : 0 < changeScale (LP.η LP.c) := by
    rw [changeScale]; exact div_pos (LP.η_pos LP.c_pos) (by linarith)
  have hcs_prod_le : changeScale (LP.η LP.β) * changeScale (LP.η LP.c) ≤
      4 * (LP.η LP.β * LP.η LP.c) := by
    have h1 := changeScale_le_two_mul hηβ0 hηβ1
    have h2 := changeScale_le_two_mul hηc0 hηc1
    nlinarith
  have hoverlap : Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64 ≤
      (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
        ∂LC.mu1 k (TC.Dat k)).re := by
    have hI_pos : 0 ≤ (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
        ∂LC.mu1 k (TC.Dat k)).re := by
      have : 0 < changeScale (LP.η LP.β) * changeScale (LP.η LP.c) *
          (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
            ∂LC.mu1 k (TC.Dat k)).re := by linarith
      exact (pos_of_mul_pos_right this (mul_pos hcsβ_pos hcsc_pos).le).le
    have hbound : LP.score / 16 ≤ 4 * (LP.η LP.β * LP.η LP.c) *
        (∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, star (X θ s t) ⬝ᵥ Y θ s t
          ∂LC.mu1 k (TC.Dat k)).re := by
      have h1 := mul_le_mul_of_nonneg_right hcs_prod_le hI_pos
      linarith
    rw [TC.LowParams.score] at hbound
    have hpos_η : 0 < LP.η LP.β * LP.η LP.c := mul_pos (LP.η_pos LP.β_pos) (LP.η_pos LP.c_pos)
    nlinarith
  have hcont_mulVec : ∀ {α β : Type} [Fintype α] [Fintype β]
      {M : LC.Theta1 k (TC.Dat k) → Matrix α β ℂ} {v : LC.Theta1 k (TC.Dat k) → β → ℂ},
      Continuous M → Continuous v → Continuous fun θ => M θ *ᵥ v θ := by
    intro α β _ _ M v hM hv
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul
      ((continuous_apply j).comp hv)
  have hcont_op1 : ∀ (r : TC.Addr P.L) {M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k)},
      Continuous M → Continuous fun θ => (psiRegs P k (TC.Dat k)).op1 r (M θ) := by
    intro r M hM
    refine continuous_pi fun ω₁ => continuous_pi fun ω₂ => ?_
    simp only [TC.Regs.op1, TC.Lens.op_apply]
    cases ((psiRegs P k (TC.Dat k)).lens r).link ω₁ ω₂ with
    | none => exact continuous_const
    | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
  have hcont_Xh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Xh :=
    TC.continuous_defect.comp (continuous_fst.comp continuous_fst)
  have hcont_Yh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Yh :=
    TC.continuous_defect.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hcont_Zh : Continuous fun θ : LC.Theta1 k (TC.Dat k) => TC.defect θ.Zh :=
    TC.continuous_defect.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hcont_X : ∀ s t, Continuous fun θ => X θ s t := fun s t =>
    hcont_mulVec continuous_const (hcont_mulVec (hcont_op1 .ref hcont_Xh)
      (hcont_mulVec (hcont_op1 (Oreg s) hcont_Zh) (continuous_ψ P S _ _ _ _ _ false)))
  have hcont_Y : ∀ s t, Continuous fun θ => Y θ s t := fun s t =>
    hcont_mulVec continuous_const (hcont_mulVec (hcont_op1 .ref hcont_Yh)
      (continuous_ψ P S _ _ _ _ _ true))
  have hX_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => ∑ ω, ‖X θ s t ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp (hcont_X s t)).norm.pow 2)
  have hY_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => ∑ ω, ‖Y θ s t ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ => ((continuous_apply ω).comp (hcont_Y s t)).norm.pow 2)
  have hXY_int : ∀ s ∈ slotsA P, ∀ t ∈ slotsB P,
      Integrable (fun θ => star (X θ s t) ⬝ᵥ Y θ s t) (LC.mu1 k (TC.Dat k)) := fun s _ t _ =>
    LC.integrable_compact_of_continuous _
      (continuous_finsetSum _ fun ω _ =>
        ((continuous_apply ω).comp (hcont_X s t)).star.mul ((continuous_apply ω).comp (hcont_Y s t)))
  have hX_le : ∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖X θ s t ω‖ ^ 2
      ∂LC.mu1 k (TC.Dat k) ≤ CW * LP.pi LP.c := by
    have hswap : (fun θ => ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖X θ s t ω‖ ^ 2) =
        fun θ => ∑ t ∈ slotSet P (!false), ∑ s ∈ slotSet P false, ∑ ω, ‖X θ s t ω‖ ^ 2 := by
      funext θ; exact Finset.sum_comm
    rw [hswap]
    exact W_le_of_pathZero P hPB LP S hCount hn false hε (hε_min.trans (min_le_right _ _))
      (fun θ => TC.defect θ.Xh) (fun θ => TC.defect θ.Zh)
      (fun θ => TC.norm_defect_le θ.Xh) (fun θ => TC.norm_defect_le θ.Zh)
  have hY_le : ∫ θ, ∑ s ∈ slotsA P, ∑ t ∈ slotsB P, ∑ ω, ‖Y θ s t ω‖ ^ 2
      ∂LC.mu1 k (TC.Dat k) ≤ CW * LP.pi LP.β := by
    simp_rw [hY_eq]
    exact W_le_of_pathZero P hPB LP S hCount hn true hε (hε_min.trans (min_le_left _ _))
      (fun θ => TC.defect θ.Yh) (fun _ => 1)
      (fun θ => TC.norm_defect_le θ.Yh) (fun _ => LAppOrderedMassAux.norm_one_le_one_l2 k)
  have hpiβ_pos : 0 < LP.pi LP.β := LP.pi_pos LP.β_pos
  have hpic_pos : 0 < LP.pi LP.c := LP.pi_pos LP.c_pos
  have hsplit := ordered_mass_of_overlap (LC.mu1 k (TC.Dat k)) (slotsA P) (slotsB P)
    (fun s t => s < t) X Y (by positivity)
    (mul_pos CW_pos hpic_pos) (mul_pos CW_pos hpiβ_pos)
    hX_int hY_int hXY_int hoverlap hX_le hY_le
  rcases hsplit with h1 | h2
  · refine ⟨false, fun θ => TC.defect θ.Xh, fun θ => TC.defect θ.Zh,
      Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    have hlhs : (Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64) ^ 2 / (4 * (CW * LP.pi LP.β)) =
        c2Ord * LP.pi LP.c := by
      rw [div_pow, Real.sq_sqrt (mul_pos hpiβ_pos hpic_pos).le, c2Ord_eq]
      field_simp [hpiβ_pos.ne', CW_pos.ne']
    have hrhs : (fun θ => ∑ s ∈ slotsA P, ∑ t ∈ slotsB P,
          if s < t then 0 else ∑ ω, ‖X θ s t ω‖ ^ 2) =
        fun θ => ∑ t ∈ slotSet P (!false), ∑ s ∈ slotSet P false,
          if t < s then ∑ ω, ‖X θ s t ω‖ ^ 2 else 0 := by
      funext θ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ t := ne_of_mem_slotSet_ne (by decide) hs ht
      by_cases hst : s < t
      · rw [if_pos hst, if_neg (not_lt.mpr hst.le)]
      · rw [if_neg hst, if_pos (lt_of_le_of_ne (not_lt.mp hst) hne.symm)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hlhs, ← hrhs]
    exact h1
  · refine ⟨true, fun θ => TC.defect θ.Yh, fun _ => 1,
      Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    have hlhs : (Real.sqrt (LP.pi LP.β * LP.pi LP.c) / 64) ^ 2 / (4 * (CW * LP.pi LP.c)) =
        c2Ord * LP.pi LP.β := by
      rw [div_pow, Real.sq_sqrt (mul_pos hpiβ_pos hpic_pos).le, c2Ord_eq]
      field_simp [hpic_pos.ne', CW_pos.ne']
    simp only [↓reduceIte]
    rw [← hlhs]
    simpa [hY_eq] using h2

end PathZero

end

end Indefinite.LApp
