import Indefinite.LAppRetainedA

/-!
# Retained weight `eq:retained` (`LAppRetained`, claim `[L20]`)

Tier C module `LAppRetained` (row `LAppRetained` of Tier C outline Part 5.7, Lemma 9
chain).  Its first, self-contained part `LAppRetainedA` (constants `c3Ret`, `retTarget`,
`retErrFirst`, `retErrSecond`, `retErr`, `retTail`, `retLamMax`, `retAlphaMax`, `nRet`,
`weightedVec`, **`weighted_vector_normSq`**, `unweighted_sub_weighted_eq`, return-count and
outward-activation slices with their `LAppExceptional.successes_le` tails) is imported and
re-exported; consumers (`LAppMeanLow`) import this file only.

**Paper.**  Appendix D (`sections/weights.tex`), opening (`eq:retained`, lines 32–36) and
subsection `app:lost` (lines 124–141 and 210–214):
* Combining `eq:splitweights` with `[L18]` (`LAppFirstTerm.first_term_le`), `[L19]`
  (`LAppDyadic.sum_normSq_braPair_one_sub_K_le`) on each outward activation slice `act` with
  `|act| ≤ 2 y N` (`y = outLen LP π`), the exceptional tails `[L8]`(5) and `[L9]`, and
  `∑_s ‖Q_s ψ_π‖² ≤ 133 π_x` (`LAppOrderedMass.sum_normSq_braFO_le_pi`), the triangle inequality in
  the direct sum over ordered pairs `(s, t)` with `s < t` compares against `[L12]`
  (`LAppOrderedMass.ordered_mass`) and yields
  `c₃ π_x ≤ 𝔼 ∑_{s < t} ⟨Q_s B_t E_{st}⟩_{ψ_π}` with `c₃ = c₂ / 4`.
* Positivity restores all activation strings in the two-list case (`unequal.tex`).

**Plan.**  Tier C outline Part 5.7 (row `LAppRetained`: imports `LAppFirstTerm`,
`LAppDyadic`, `LAppOrderedMass`; consumer `LAppMeanLow`), Part 3.2 (split rule), R5, R21;
lower-bound appendix outline §1.B `[L20]`, §1.F (constants order), §2.B `[L20]`, and §5.3 entry
`LAppRetained` (`weighted_vector_normSq`, `retained`).

## Contents

* **Dyadic product projector `dyadProjEnv`/`dyadProjMid` and `[L9]` tail:**
  * `dyadPairs`, `dyadProjEnv`, `dyadProjMid`, `dyadicRight_subset_or_disjoint`;
  * `dyadProjMid_isHermitian`, `dyadProjMid_mul_self`, `dyadProjMid_le_one`,
    `dyadProjMid_mul_sectorProj`, `braFO_mul_liftEnv_dyadProj`, commutations with `outActProjMid`,
    `op1 .out`, `op1 .ref`, `RsMid`, and `outActProjMid_mul_KtMid_eq_weightK`;
  * `sum_normSq_dyadProj_tail_ψ_le` (for `π = true`, condition on the active subset `act ⊆
    slotSet P true` by deleting the idle slots to obtain a single-`VB` protocol with `r = 1`, then
    apply `LAppOrderedMassA.joint_row_tail_weighted` and sum over `act` using
    `∑ r^{|act|} (1 - r)^{|T| - |act|} = 1`; for `π = false`, box `A` already has `r = 1`).
* **The two difference bounds of `eq:splitweights`:**
  * `first_term_diff_le` (via `LAppFirstTerm.first_term_le`, `normSq_one_sub_jointSector_ψ_le`,
    `normSq_one_sub_retCountLE_ψ_le`);
  * `second_term_diff_le` (via `outActProjMid` decomposition,
    `LAppDyadic.sum_normSq_braPair_one_sub_K_le`, `sum_normSq_outActProj_gt_ψ_le`,
    `sum_normSq_dyadProj_tail_ψ_le`).
* **Main theorems (`[L20]`, `eq:retained`):**
  * `retained_pointwise_le`;
  * **`retained`** (family-member error hypothesis, returning the exact `(π, D_op, E_op)` from
    `ordered_mass` with `c3Ret * LP.pi (if π then LP.β else LP.c) ≤ 𝔼 ∑_{s < t} ⟨Q_s B_t E_{st}⟩`);
  * `retained_of_errLE` (wrapper from `P.ErrLE ε`, R21).

## Conventions

* `dyadProjEnv` uses `List.foldl` over `dyadPairs p` so it needs no commutativity proof inside the
  definition; all factors pairwise commute by `dyadicRight_subset_or_disjoint` and
  `LAppSymSectors` `[L6c]`.
* `retained` uses explicit constants `cs.lam ≤ retLamMax`, `cs.α ≤ retAlphaMax`, `nRet cs ≤ 2 ^ k`
  (from `LAppRetainedA`), returning the exact witness `(π, D_op, E_op)` of
  `LAppOrderedMass.ordered_mass` so downstream `LAppMeanLow` and `LAppLemma9` inherit boundedness,
  continuity and independence from the terminal Haar pairs `θ.UA, θ.VB`.

## Proof routes

* `dyadicRight_subset_or_disjoint`: WLOG `j₁ ≤ j₂`; for `j₁ = j₂` compare `r₁, r₂`; for
  `j₁ < j₂`, both endpoints of `[(2r₂+1)2^{j₂}, (2r₂+2)2^{j₂})` are multiples of `2^{j₁+1}` while
  `[(2r₁+1)2^{j₁}, (2r₁+2)2^{j₁})` sits inside `[r₁ 2^{j₁+1}, (r₁+1) 2^{j₁+1})`.
* `dyadProjMid_*`: induction on `dyadPairs p` using `sectorProj_commute_of_subset_or_disjoint`,
  `sectorProj_isHermitian`, `sectorProj_mul_self`, `braFO_mul_liftEnv_joint`, and disjointness of
  the site registers from `outActProjMid`, `.out`, `.ref`, and `RsMid`.
* `sum_normSq_dyadProj_tail_ψ_le`: union bound `1 - ∏ P_i ≤ ∑ (1 - P_i)` on the commuting dyadic
  projections (`|(dyadPairs (clog 2 m)).length| = 2^(clog 2 m) - 1 ≤ 2 (2^k)^3`).  Commute
  `corrLow` past `liftEnv` and drop fibers outside path `0` / control `orderCtrl π`.  For
  `π = false`, only `act = slotSet P false` is nonzero (`kraus_box1_idle` at `r = 1`), and apply
  `joint_row_tail_weighted` directly (`z = 1`).  For `π = true`, on each `act ⊆ slotSet P true`,
  deleting the idle slots `slotSet P true \ act` (multiplying adjacent `mid` unitaries) gives a
  protocol `Q` with `VA = boxA1` and `VB = boxB1` at `r = 1`; `outActProj *ᵥ final P` is
  `r^{|act|/2} (1 - r)^{(|T| - |act|)/2}` times the embedded `final Q`; apply
  `joint_row_tail_weighted` (`z = 1`, `ℓ = 2^j`) and sum `r^{|act|} (1 - r)^{|T| - |act|} ≤ 1`.
* `first_term_diff_le`: put `z_s := op1 .ref D₀ *ᵥ (braFO s *ᵥ ψ_π)`, split by
  `G_out * R_cnt + (1 - G_out * R_cnt)` with `a = jointRow (2^k) (effMB LP)` and
  `mMax = retCountMax cs k`; apply `LAppFirstTerm.first_term_le` and `jointRow_effMB_div_le` on the
  first part, and on the second note `1 - R_cnt(s) ≤ 1 - R_cnt(slotSet P (!π))` (diagonal),
  `‖1 - RsMid s‖ ≤ 1`, `card_slotSet_le_pow4`, `normSq_one_sub_jointSector_ψ_le`,
  `normSq_one_sub_retCountLE_ψ_le`, and `√(A + B) ≤ √A + √B`.
* `second_term_diff_le`: put `x_s := op1 .out E₀ᵀ *ᵥ (RsMid s *ᵥ z_s)` (`‖x_s‖ ≤ (1 + lam) ‖z_s‖`).
  Decompose `∑_{t ∈ slotSet P π} ‖braPair t *ᵥ (1 - KtMid t) *ᵥ x_s‖²` orthogonally over
  `act ⊆ slotSet P π` (`outActProjMid` commutes with `KtMid`, vanishes under `braPair t` for
  `t ∉ act`, and `braPair t` changes `outActiveSet` from `act` to `act.erase t`).  On `act.card >
  outActMax LP π`, use `‖1 - KtMid t‖ ≤ 1`, `card_slotSet_le_pow4`, `sum_normSq_outActProj_gt_ψ_le`
  and `(1 + lam)² ≤ 2`, `cs.δ ≤ 1 ≤ outLen LP π`.  On `act.card ≤ outActMax LP π`, use
  `outActProjMid_mul_KtMid_eq_weightK`, split by `dyadProjMid act (clog 2 act.card)`, apply
  `LAppDyadic.sum_normSq_braPair_one_sub_K_le` + `dyadic_factor_le` on the typical part (using
  orthogonality of `outActProjMid`) and `sum_normSq_dyadProj_tail_ψ_le` on the atypical part.
* `retained_pointwise_le`: drop `if s < t` on the error terms, apply `unweighted_sub_weighted_eq`,
  Minkowski in `L²` over `(s, t, ω'')`, `weighted_vector_normSq`, `first_term_diff_le`,
  `second_term_diff_le`, and `(√2 + 2) ≤ 4`, `2 √2 ≤ 3`.
* `retained`: obtain `(π, D_op, E_op)` from `LAppOrderedMass.ordered_mass` (`nOrd_le_nRet`,
  `hγ`, `hsmall`), note `‖D_op θ‖ ≤ 1`, `‖E_op θ‖ ≤ 1` (`TC.norm_defect_le`, `TC.norm_one_le`)
  and `ε ≤ LP.pi (if π then LP.β else LP.c)`, apply `retained_pointwise_le`,
  `sum_normSq_braFO_le_pi` and `ret_arith_final`, and integrate over the compact probability space
  `LC.mu1 k (TC.Dat k)` (both integrands are continuous by `continuous_ψ` and `TC.continuous_defect`).

Private helpers go in the namespace `Indefinite.LApp.LAppRetainedAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Dyadic product projector and `[L9]` tail on outward activation slices -/

section DyadProj

/-- List of all dyadic right-sibling indices `(j, r)` with `j < p` and `r < 2^(p - 1 - j)`. -/
def dyadPairs (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun j => (List.range (2 ^ (p - 1 - j))).map fun r => (j, r)

theorem dyadPairs_length_le (p : ℕ) : (dyadPairs p).length ≤ 2 ^ p := by
  have hlen : ∀ m : ℕ, (dyadPairs m).length + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp [dyadPairs]
    | succ m ih =>
      have h1 : dyadPairs (m + 1) =
          (List.range m).flatMap (fun j => (List.range (2 ^ (m - j))).map fun r => (j, r)) ++
            [(m, 0)] := by
        simp [dyadPairs, List.range_succ, List.flatMap_append]
      rw [h1, List.length_append, List.length_singleton, List.length_flatMap]
      have hsum : ((List.range m).map fun j => ((List.range (2 ^ (m - j))).map fun r => (j, r)).length).sum =
          2 * ((List.range m).map fun j => ((List.range (2 ^ (m - 1 - j))).map fun r => (j, r)).length).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        have hjm : j < m := List.mem_range.mp hj
        simp only [List.length_map, List.length_range]
        rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ, mul_comm]
      rw [hsum]
      have ih' : ((List.range m).map fun j => ((List.range (2 ^ (m - 1 - j))).map fun r => (j, r)).length).sum + 1 = 2 ^ m := by
        simpa [dyadPairs, List.length_flatMap] using ih
      rw [pow_succ]
      omega
  have := hlen p
  omega

/-- Any two dyadic right siblings in the tree on `S` are either nested or disjoint. -/
theorem dyadicRight_subset_or_disjoint {L : ℕ} (S : Finset (Fin L)) (j₁ r₁ j₂ r₂ : ℕ) :
    dyadicRight S j₁ r₁ ⊆ dyadicRight S j₂ r₂ ∨
      dyadicRight S j₂ r₂ ⊆ dyadicRight S j₁ r₁ ∨
      Disjoint (dyadicRight S j₁ r₁) (dyadicRight S j₂ r₂) := by
  have aux : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ ≤ a₂ →
      dyadicRight S a₁ b₁ ⊆ dyadicRight S a₂ b₂ ∨
        Disjoint (dyadicRight S a₁ b₁) (dyadicRight S a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rcases lt_trichotomy b₁ b₂ with hr | rfl | hr
      · right
        refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
        simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter] at h1 h2
        have hpos : 0 < 2 ^ a₁ := by positivity
        nlinarith
      · left; exact Finset.Subset.rfl
      · right
        refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
        simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter] at h1 h2
        have hpos : 0 < 2 ^ a₁ := by positivity
        nlinarith
    · set m : ℕ := 2 ^ (a₂ - (a₁ + 1))
      have hm : 2 ^ a₂ = m * 2 ^ (a₁ + 1) := by
        rw [← pow_add, show a₂ - (a₁ + 1) + (a₁ + 1) = a₂ by omega]
      have hp : 2 ^ (a₁ + 1) = 2 * 2 ^ a₁ := by rw [pow_succ]; ring
      by_cases h1 : b₁ < (2 * b₂ + 1) * m
      · right
        refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
        simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter] at hs1 hs2
        have h2a : (2 * b₂ + 1) * 2 ^ a₂ = (2 * b₂ + 1) * m * 2 ^ (a₁ + 1) := by rw [hm]; ring
        have hstep : (2 * b₁ + 2) * 2 ^ a₁ ≤ (2 * b₂ + 1) * 2 ^ a₂ := by
          rw [h2a, hp]
          have : b₁ + 1 ≤ (2 * b₂ + 1) * m := h1
          nlinarith
        omega
      · by_cases h2 : (2 * b₂ + 2) * m ≤ b₁
        · right
          refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
          simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter] at hs1 hs2
          have h2b : (2 * b₂ + 2) * 2 ^ a₂ = (2 * b₂ + 2) * m * 2 ^ (a₁ + 1) := by rw [hm]; ring
          have hstep : (2 * b₂ + 2) * 2 ^ a₂ ≤ (2 * b₁ + 1) * 2 ^ a₁ := by
            rw [h2b, hp]; nlinarith
          omega
        · left
          intro s hs1
          simp only [dyadicRight, dyadicSlotSet, Finset.mem_filter] at hs1 ⊢
          have h2a : (2 * b₂ + 1) * 2 ^ a₂ = (2 * b₂ + 1) * m * 2 ^ (a₁ + 1) := by rw [hm]; ring
          have h2b : (2 * b₂ + 2) * 2 ^ a₂ = (2 * b₂ + 2) * m * 2 ^ (a₁ + 1) := by rw [hm]; ring
          have hlo : (2 * b₂ + 1) * 2 ^ a₂ ≤ (2 * b₁ + 1) * 2 ^ a₁ := by
            rw [h2a, hp]; have : (2 * b₂ + 1) * m ≤ b₁ := not_lt.mp h1; nlinarith
          have hhi : (2 * b₁ + 2) * 2 ^ a₁ ≤ (2 * b₂ + 2) * 2 ^ a₂ := by
            rw [h2b, hp]; have : b₁ + 1 ≤ (2 * b₂ + 2) * m := not_le.mp h2; nlinarith
          exact ⟨hs1.1, hlo.trans hs1.2.1, lt_of_lt_of_le hs1.2.2 hhi⟩
  rcases le_total j₁ j₂ with h | h
  · rcases aux (b₁ := r₁) (b₂ := r₂) h with hs | hd
    · exact Or.inl hs
    · exact Or.inr (Or.inr hd)
  · rcases aux (b₁ := r₂) (b₂ := r₁) h with hs | hd
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hd.symm)

namespace LAppRetainedAux

private theorem foldl_commute {α β : Type*} [Fintype β] [DecidableEq β]
    (l : List α) (f : α → CMatrix β) (X : CMatrix β) (init : CMatrix β)
    (hinit : Commute init X) (hX : ∀ a ∈ l, Commute (f a) X) :
    Commute (l.foldl (fun M a => M * f a) init) X := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (init * f a) (hinit.mul_left (hX a (List.mem_cons_self ..)))
      fun b hb => hX b (List.mem_cons_of_mem a hb)

private theorem foldl_isHermitian {α β : Type*} [Fintype β] [DecidableEq β]
    (l : List α) (f : α → CMatrix β) (init : CMatrix β)
    (hinit : init.IsHermitian) (hf : ∀ a ∈ l, (f a).IsHermitian)
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b))
    (hc_init : ∀ a ∈ l, Commute init (f a)) :
    (l.foldl (fun M a => M * f a) init).IsHermitian := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    refine ih (init * f a) ?_ (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcomm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
      (fun b hb => (hc_init b (List.mem_cons_of_mem a hb)).mul_left
        (hcomm a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hf a (List.mem_cons_self ..)).eq,
      hinit.eq, (hc_init a (List.mem_cons_self ..)).symm.eq]

private theorem foldl_mul_self {α β : Type*} [Fintype β] [DecidableEq β]
    (l : List α) (f : α → CMatrix β) (init : CMatrix β)
    (hinit : init * init = init) (hf : ∀ a ∈ l, f a * f a = f a)
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b))
    (hc_init : ∀ a ∈ l, Commute init (f a)) :
    l.foldl (fun M a => M * f a) init * l.foldl (fun M a => M * f a) init =
      l.foldl (fun M a => M * f a) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    refine ih (init * f a) ?_ (fun b hb => hf b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcomm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
      (fun b hb => (hc_init b (List.mem_cons_of_mem a hb)).mul_left
        (hcomm a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb)))
    calc init * f a * (init * f a)
        = init * (f a * init) * f a := by simp only [Matrix.mul_assoc]
      _ = init * (init * f a) * f a := by rw [(hc_init a (List.mem_cons_self ..)).symm.eq]
      _ = (init * init) * (f a * f a) := by simp only [Matrix.mul_assoc]
      _ = init * f a := by rw [hinit, hf a (List.mem_cons_self ..)]

private theorem foldl_absorb_left {α β : Type*} [Fintype β] [DecidableEq β]
    (l : List α) (f : α → CMatrix β) (init : CMatrix β) (x : α)
    (hx : x ∈ l) (hidem : f x * f x = f x)
    (hcomm : ∀ a ∈ l, Commute (f x) (f a))
    (hc_init : Commute (f x) init) :
    f x * l.foldl (fun M a => M * f a) init = l.foldl (fun M a => M * f a) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have hcomm_tl : Commute (f x) (tl.foldl (fun M b => M * f b) (init * f x)) :=
        (foldl_commute tl f (f x) (init * f x)
          (hc_init.symm.mul_left (Commute.refl _))
          fun b hb => (hcomm b (List.mem_cons_of_mem x hb)).symm).symm
      have hpull : ∀ (m : List α) (z : CMatrix β),
          (∀ b ∈ m, Commute (f x) (f b)) →
          f x * m.foldl (fun M b => M * f b) z = m.foldl (fun M b => M * f b) (f x * z) := by
        intro m
        induction m with
        | nil => intro z _; rfl
        | cons b rest ihr =>
          intro z hcm
          simp only [List.foldl_cons]
          rw [ihr (z * f b) fun c hc => hcm c (List.mem_cons_of_mem b hc)]
          congr 1; exact (Matrix.mul_assoc _ _ _).symm
      rw [hpull tl (init * f x) fun b hb => hcomm b (List.mem_cons_of_mem x hb)]
      congr 1
      rw [← Matrix.mul_assoc, hc_init.eq, Matrix.mul_assoc, hidem]
    · exact ih (init * f a) htl
        (fun b hb => hcomm b (List.mem_cons_of_mem a hb))
        (hc_init.mul_right (hcomm a (List.mem_cons_self ..)))

private theorem one_sub_foldl_le_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (l : List α) (f : α → CMatrix β) (init : CMatrix β)
    (hinit_h : init.IsHermitian) (hinit_p : init * init = init)
    (hf_h : ∀ a ∈ l, (f a).IsHermitian) (hf_p : ∀ a ∈ l, f a * f a = f a)
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b))
    (hc_init : ∀ a ∈ l, Commute init (f a)) :
    (1 : CMatrix β) - l.foldl (fun M a => M * f a) init ≤
      (1 - init) + (l.map fun a => (1 : CMatrix β) - f a).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hinit'_h : (init * f a).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hf_h a (List.mem_cons_self ..)).eq,
        hinit_h.eq, (hc_init a (List.mem_cons_self ..)).symm.eq]
    have hinit'_p : (init * f a) * (init * f a) = init * f a := by
      calc init * f a * (init * f a)
          = init * (f a * init) * f a := by simp only [Matrix.mul_assoc]
        _ = init * (init * f a) * f a := by rw [(hc_init a (List.mem_cons_self ..)).symm.eq]
        _ = (init * init) * (f a * f a) := by simp only [Matrix.mul_assoc]
        _ = init * f a := by rw [hinit_p, hf_p a (List.mem_cons_self ..)]
    have hstep := ih (init * f a) hinit'_h hinit'_p
      (fun b hb => hf_h b (List.mem_cons_of_mem a hb))
      (fun b hb => hf_p b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcomm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
      (fun b hb => (hc_init b (List.mem_cons_of_mem a hb)).mul_left
        (hcomm a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb)))
    have h2 : (1 : CMatrix β) - init * f a ≤ (1 - init) + (1 - f a) := by
      rw [Matrix.le_iff]
      have heq : (1 - init) + (1 - f a) - (1 - init * f a) = (1 - init) * (1 - f a) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]; abel
      rw [heq]
      have hc : Commute (1 - init) (1 - f a) :=
        (Commute.one_left (1 - f a)).sub_left
          ((Commute.one_right init).sub_right (hc_init a (List.mem_cons_self ..)))
      have hh : ((1 - init) * (1 - f a)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
          (Matrix.isHermitian_one.sub (hf_h a (List.mem_cons_self ..))).eq,
          (Matrix.isHermitian_one.sub hinit_h).eq, hc.symm.eq]
      have hp : ((1 - init) * (1 - f a)) * ((1 - init) * (1 - f a)) = (1 - init) * (1 - f a) := by
        have hp1 : (1 - init) * (1 - init) = 1 - init := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hinit_p]; abel
        have hp2 : (1 - f a) * (1 - f a) = 1 - f a := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            hf_p a (List.mem_cons_self ..)]; abel
        calc (1 - init) * (1 - f a) * ((1 - init) * (1 - f a))
            = (1 - init) * ((1 - f a) * (1 - init)) * (1 - f a) := by simp only [Matrix.mul_assoc]
          _ = (1 - init) * ((1 - init) * (1 - f a)) * (1 - f a) := by rw [hc.symm.eq]
          _ = ((1 - init) * (1 - init)) * ((1 - f a) * (1 - f a)) := by simp only [Matrix.mul_assoc]
          _ = (1 - init) * (1 - f a) := by rw [hp1, hp2]
      exact TC.posSemidef_of_isProj hh hp
    refine hstep.trans ?_
    rw [← add_assoc]
    exact add_le_add h2 le_rfl

private theorem isSome_activeTag_tagPJoint_set {k : ℕ} {κ : Type}
    (l : LC.Lab1 k κ) (v : TC.Dat k × TC.Dat k) :
    ((activeTagLens k κ).get (tagPJointLens.set l v)).isSome =
      ((activeTagLens k κ).get l).isSome := by
  cases l <;> rfl

private theorem isSome_activeTag_inLens_set {k : ℕ} {κ : Type}
    (l : LC.Lab1 k κ) (v : TC.Dat k) :
    ((activeTagLens k κ).get ((LC.Lab1.inLens (k := k) (κ := κ)).set l v)).isSome =
      ((activeTagLens k κ).get l).isSome := by
  cases l <;> rfl

private theorem isSome_activeTag_outLens_set {k : ℕ} {κ : Type}
    (l : LC.Lab1 k κ) (v : TC.Dat k) :
    ((activeTagLens k κ).get ((LC.Lab1.outLens (k := k) (κ := κ)).set l v)).isSome =
      ((activeTagLens k κ).get l).isSome := by
  cases l <;> rfl

private theorem isSome_activeTag_slotTag_set {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ V : Type}
    (ℓ : TC.Lens (LC.Lab1 k κ) V) (hℓ : ∀ l v,
      ((activeTagLens k κ).get (ℓ.set l v)).isSome = ((activeTagLens k κ).get l).isSome)
    (i : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (v : V) :
    (((slotTagLens P ℓ i).option.set o v).bind (slotTagLens P (activeTagLens k κ) i).get).isSome =
      (o.bind (slotTagLens P (activeTagLens k κ) i).get).isSome := by
  cases o with
  | none => rfl
  | some x =>
    cases x with
    | inl l =>
      cases hpat : P.pattern i
      · simp only [TC.Lens.option, slotTagLens, hpat, Bool.false_eq_true, ↓reduceIte,
          TC.Lens.sum, Option.bind_some, Option.map_some, Sum.map_inl]
        exact hℓ l v
      · simp only [TC.Lens.option, slotTagLens, hpat, ↓reduceIte,
          TC.Lens.sum, Option.bind_some, Option.map_some, Sum.map_inl]
        rfl
    | inr l =>
      cases hpat : P.pattern i
      · simp only [TC.Lens.option, slotTagLens, hpat, Bool.false_eq_true, ↓reduceIte,
          TC.Lens.sum, Option.bind_some, Option.map_some, Sum.map_inr]
        rfl
      · simp only [TC.Lens.option, slotTagLens, hpat, ↓reduceIte,
          TC.Lens.sum, Option.bind_some, Option.map_some, Sum.map_inr]
        exact hℓ l v

private theorem envJointSites_sectorProj_commute_outAct {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (sites : Finset (Fin P.L)) (a : ℕ) (π : Bool) (act : Finset (Fin P.L)) :
    Commute ((envJointSites P k κ).sectorProj false a sites) (outActProjEnv P k κ π act) := by
  set F := envJointSites P k κ
  have hpres : ∀ (j : Fin P.L) (e : LowEnv P k κ) (v : TC.Dat k × TC.Dat k) (i : Fin P.L),
      (((((F.lens j).set e v) i).bind (slotTagLens P (activeTagLens k κ) i).get).isSome) =
        (((e i).bind (slotTagLens P (activeTagLens k κ) i).get).isSome) := by
    intro j e v i
    by_cases hij : i = j
    · subst hij
      have hset_i : (F.lens i).set e v i = (slotTagLens P tagPJointLens i).option.set (e i) v := by
        simp [F, envJointSites, TC.Lens.pi, Function.update_self]
      rw [hset_i]
      exact isSome_activeTag_slotTag_set P tagPJointLens isSome_activeTag_tagPJoint_set i (e i) v
    · simp [F, envJointSites, TC.Lens.pi, Function.update_of_ne hij]
  have hwrite : ∀ (T : Finset (Fin P.L)) (g : T → TC.Dat k × TC.Dat k) (e : LowEnv P k κ),
      outActiveSet P π (F.writeOn T g e) = outActiveSet P π e := by
    intro T g e
    refine Finset.filter_congr fun i _ => ?_
    unfold SiteFamily.writeOn
    suffices h : ∀ (l : List T),
        (((l.foldr (fun (q : T) e' => (F.lens q.1).set e' (g q)) e) i).bind
          (slotTagLens P (activeTagLens k κ) i).get).isSome =
        (((e i).bind (slotTagLens P (activeTagLens k κ) i).get).isSome) by
      rw [h T.attach.toList]
    intro l
    induction l with
    | nil => rfl
    | cons q tl ih => simp only [List.foldr_cons]; rw [hpres, ih]
  have hN : Commute (F.Nsym false (a + 1) sites) (outActProjEnv P k κ π act) := by
    change F.Nsym false (a + 1) sites * outActProjEnv P k κ π act =
      outActProjEnv P k κ π act * F.Nsym false (a + 1) sites
    ext e₁ e₂
    rw [outActProjEnv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases heq : outActiveSet P π e₁ = outActiveSet P π e₂
    · rw [heq, mul_comm]
    · suffices h0 : F.Nsym false (a + 1) sites e₁ e₂ = 0 by simp [h0]
      rw [SiteFamily.Nsym_def, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [SiteFamily.symProjAt, TC.Lens.op_apply]
      cases hl : (F.lensOn T).link e₁ e₂ with
      | none => rfl
      | some p =>
        exfalso; apply heq
        have ⟨hg1, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful T)).mp hl
        have hsome : ∀ i : T, ((F.lens i.1).get e₁).isSome = true := by
          by_contra hn
          dsimp only [SiteFamily.lensOn] at hg1
          rw [dif_neg hn] at hg1
          cases hg1
        have hset' : F.writeOn T p.2 e₁ = e₂ := by
          dsimp only [SiteFamily.lensOn] at hset
          rw [if_pos hsome] at hset
          exact hset
        rw [← hset', hwrite]
  exact nullProj_commute hN

private theorem normSq_mul_le_of_norm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) {c : ℝ} (hc : 0 ≤ c) (hM : ‖M‖ ≤ c)
    (v : β → ℂ) :
    ∑ i : α, ‖(M *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j : β, ‖v j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h1 : ‖Matrix.toEuclideanLin M (WithLp.toLp 2 v)‖ ≤ c * ‖WithLp.toLp 2 v‖ :=
    h.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h2 : ‖Matrix.toEuclideanLin M (WithLp.toLp 2 v)‖ ^ 2 ≤ (c * ‖WithLp.toLp 2 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h2

private theorem liftEnv_mul_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (A B : CMatrix (LowEnv P k κ)) :
    liftEnv P k κ (A * B) = liftEnv P k κ A * liftEnv P k κ B := by
  ext ω₁ ω₂
  rw [Matrix.mul_apply, liftEnv, Matrix.of_apply]
  by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
  · rw [if_pos h, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ω₁.1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω₁.2.1]
      · refine Finset.sum_congr rfl fun e _ => ?_
        simp [liftEnv, h]
      · intro r _ hr; refine Finset.sum_eq_zero fun e _ => by simp [liftEnv, Ne.symm hr]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro x _ hx; refine Finset.sum_eq_zero fun re _ => by simp [liftEnv, Ne.symm hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun ω _ => ?_
    simp only [liftEnv, Matrix.of_apply]
    by_cases h1 : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1
    · have h2 : ¬ (ω.1 = ω₂.1 ∧ ω.2.1 = ω₂.2.1) := fun ⟨a, b⟩ => h ⟨h1.1.trans a, h1.2.trans b⟩
      simp [h2]
    · simp [h1]

private theorem liftEnv_one {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ] :
    liftEnv P k κ 1 = 1 := by
  ext ω₁ ω₂
  by_cases h : ω₁ = ω₂
  · subst h; simp [liftEnv]
  · by_cases h1 : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
    · have h2 : ω₁.2.2 ≠ ω₂.2.2 := fun he => h (Prod.ext h1.1 (Prod.ext h1.2 he))
      simp [liftEnv, h, h1, h2]
    · simp [liftEnv, h, h1]

private theorem liftEnv_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    {G : CMatrix (LowEnv P k κ)} (hG : G.IsHermitian) :
    (liftEnv P k κ G).IsHermitian := by
  ext ω₁ ω₂
  simp only [Matrix.conjTranspose_apply, liftEnv, Matrix.of_apply]
  by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    exact congrFun (congrFun hG.eq ω₁.2.2) ω₂.2.2
  · have h' : ¬ (ω₂.1 = ω₁.1 ∧ ω₂.2.1 = ω₁.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h, h']

private theorem baseEnvMask_full_commute_env {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (G : CMatrix (LowEnv P k κ))
    (hpres : ∀ e₁ e₂ : LowEnv P k κ, G e₁ e₂ ≠ 0 →
      ∀ i : Fin P.L,
        (match P.pattern i, e₁ i with
          | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
        (match P.pattern i, e₂ i with
          | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False)) :
    Commute G (baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k))) := by
  classical
  let okSlot : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Prop := fun i o =>
    match P.pattern i, o with
    | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False
  have hdiag : baseEnvMask P κ (fun _ => (SlotInsert.full : SlotInsert k)) =
      Matrix.diagonal fun e : LowEnv P k κ =>
        if ∀ i : Fin P.L, okSlot i (e i) then (1 : ℂ) else 0 := by
    ext e' e
    simp only [baseEnvMask, envMaskOp, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : e' = e
    · subst h; rw [if_pos rfl]
      by_cases hok : ∀ i, okSlot i (e' i)
      · rw [if_pos hok]
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := hok i
        cases he : e' i with
        | none => rw [he] at hi; cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi
        | some x =>
          rw [he] at hi
          cases x with
          | inl l => cases hpat : P.pattern i <;> simp [okSlot, hpat, SlotInsert.toLabOp] at hi ⊢
          | inr l => cases hpat : P.pattern i <;> simp [okSlot, hpat, SlotInsert.toLabOp] at hi ⊢
      · rw [if_neg hok]
        push Not at hok; obtain ⟨i, hi⟩ := hok
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases he : e' i with
        | none => simp
        | some x =>
          rw [he] at hi
          cases x with
          | inl l => cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi ⊢
          | inr l => cases hpat : P.pattern i <;> simp [okSlot, hpat] at hi ⊢
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, e' i ≠ e i := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases h1 : e' i with
      | none => simp
      | some x =>
        cases h2 : e i with
        | none => simp
        | some y =>
          have hxy : x ≠ y := fun he => hi (by rw [h1, h2, he])
          cases x with
          | inl l₁ => cases y with
            | inl l₂ =>
              have hl : l₁ ≠ l₂ := fun he => hxy (congrArg Sum.inl he)
              cases hpat : P.pattern i <;> simp [SlotInsert.toLabOp, hl]
            | inr _ => cases hpat : P.pattern i <;> simp
          | inr l₁ => cases y with
            | inl _ => cases hpat : P.pattern i <;> simp
            | inr l₂ =>
              have hl : l₁ ≠ l₂ := fun he => hxy (congrArg Sum.inr he)
              cases hpat : P.pattern i <;> simp [SlotInsert.toLabOp, hl]
  rw [hdiag]
  change G * Matrix.diagonal _ = Matrix.diagonal _ * G
  ext e₁ e₂
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : G e₁ e₂ = 0
  · simp [h0]
  · have hiff : (∀ i, okSlot i (e₁ i)) ↔ (∀ i, okSlot i (e₂ i)) :=
      forall_congr' fun i => hpres e₁ e₂ h0 i
    simp [hiff, mul_comm]

private theorem kronecker_sub_r {α β : Type*} (A : CMatrix α) (B C : CMatrix β) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem kronecker_sum_r {α β ι : Type*} (A : CMatrix α) (s : Finset ι)
    (f : ι → CMatrix β) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem one_sub_kron_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : CMatrix β) :
    (1 : CMatrix (α × β)) - (1 : CMatrix α) ⊗ₖ B = (1 : CMatrix α) ⊗ₖ (1 - B) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [Matrix.kroneckerMap_apply, ha, hb]

private theorem normSq_sqrt_add_le {α : Type*} [Fintype α] (f g : α → ℂ) :
    Real.sqrt (∑ i : α, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : α, ‖f i‖ ^ 2) + Real.sqrt (∑ i : α, ‖g i‖ ^ 2) := by
  have h1 : ‖WithLp.toLp 2 f + WithLp.toLp 2 g‖ ≤ ‖WithLp.toLp 2 f‖ + ‖WithLp.toLp 2 g‖ :=
    norm_add_le _ _
  have heq : ∀ x : α → ℂ, ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ i : α, ‖x i‖ ^ 2) := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simpa only [heq, Pi.add_apply] using h1

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem normSq_hermIdem_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : CMatrix α} (hGh : G.IsHermitian) (hGp : G * G = G) (v : α → ℂ) :
    ∑ i : α, ‖(G *ᵥ v) i‖ ^ 2 ≤ ∑ i : α, ‖v i‖ ^ 2 := by
  have h1 : (Gᴴ * G) ≤ 1 := by rw [hGh.eq, hGp]; exact TC.isProj_le_one hGh hGp
  have hq : ∑ i : α, ‖(G *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Gᴴ * G) *ᵥ v)).re := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  have hle : (star v ⬝ᵥ ((1 - Gᴴ * G) *ᵥ v)).re ≥ 0 :=
    (Complex.le_def.mp ((Matrix.le_iff.mp h1).dotProduct_mulVec_nonneg v)).1
  rw [hq]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hle
  have hself : (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  linarith

private theorem outActProjEnv_commute_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) (f : LowEnv P k κ → ℂ) :
    Commute (outActProjEnv P k κ π act) (Matrix.diagonal f) := by
  change outActProjEnv P k κ π act * Matrix.diagonal f =
    Matrix.diagonal f * outActProjEnv P k κ π act
  rw [outActProjEnv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext e; exact mul_comm _ _

private theorem outActProjMid_eq_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) :
    outActProjMid P k κ π act =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if outActiveSet P π ω'.2.2 = act then (1 : ℂ) else 0 := by
  ext ω₁ ω₂
  by_cases h : ω₁ = ω₂
  · subst h; simp [outActProjMid, outActProjEnv]
  · by_cases h1 : ω₁.1 = ω₂.1
    · by_cases h2 : ω₁.2.1 = ω₂.2.1
      · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
        simp [outActProjMid, outActProjEnv, h, h3]
      · simp [outActProjMid, outActProjEnv, h, h2]
    · simp [outActProjMid, outActProjEnv, h, h1]

private theorem outActProjMid_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) :
    (outActProjMid P k κ π act).IsHermitian := by
  rw [outActProjMid_eq_diag, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp

private theorem outActProjMid_mul_self {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) :
    outActProjMid P k κ π act * outActProjMid P k κ π act = outActProjMid P k κ π act := by
  rw [outActProjMid_eq_diag, Matrix.diagonal_mul_diagonal]
  congr 1; funext _; split_ifs <;> simp

private theorem outActProjMid_commute_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) (f : MidCfg P k κ → ℂ) :
    Commute (outActProjMid P k κ π act) (Matrix.diagonal f) := by
  rw [outActProjMid_eq_diag]
  change Matrix.diagonal _ * Matrix.diagonal f = Matrix.diagonal f * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext _; exact mul_comm _ _

private theorem tagCProjMid_eq_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (i : Fin P.L) :
    tagCProjMid P k κ i =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagC P i (ω'.2.2 i) then (1 : ℂ) else 0 := by
  ext ω₁ ω₂
  by_cases h : ω₁ = ω₂
  · subst h; simp [tagCProjMid, tagCProjEnv]
  · by_cases h1 : ω₁.1 = ω₂.1
    · by_cases h2 : ω₁.2.1 = ω₂.2.1
      · have h3 : ω₁.2 ≠ ω₂.2 := fun h3 => h (Prod.ext h1 h3)
        have h4 : ω₁.2.2 ≠ ω₂.2.2 := fun h4 => h (Prod.ext h1 (Prod.ext h2 h4))
        simp [tagCProjMid, tagCProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, h, h3, h4]
      · have h3 : ω₁.2 ≠ ω₂.2 := fun h3 => h (Prod.ext h1 h3)
        simp [tagCProjMid, tagCProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, h, h2, h3]
    · simp [tagCProjMid, tagCProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, h, h1]

private theorem tagPProjMid_eq_diag {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [DecidableEq κ]
    (i : Fin P.L) :
    tagPProjMid P k κ i =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P i (ω'.2.2 i) then (1 : ℂ) else 0 := by
  ext ω₁ ω₂
  by_cases h : ω₁ = ω₂
  · subst h; simp [tagPProjMid, tagPProjEnv]
  · by_cases h1 : ω₁.1 = ω₂.1
    · by_cases h2 : ω₁.2.1 = ω₂.2.1
      · have h3 : ω₁.2 ≠ ω₂.2 := fun h3 => h (Prod.ext h1 h3)
        have h4 : ω₁.2.2 ≠ ω₂.2.2 := fun h4 => h (Prod.ext h1 (Prod.ext h2 h4))
        simp [tagPProjMid, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, h, h3, h4]
      · have h3 : ω₁.2 ≠ ω₂.2 := fun h3 => h (Prod.ext h1 h3)
        simp [tagPProjMid, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, h, h2, h3]
    · simp [tagPProjMid, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, h, h1]

private theorem outActProjMid_commute_op1 {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    Commute (outActProjMid P k κ π act) ((midRegs P k κ).op1 a A) := by
  change outActProjMid P k κ π act * (midRegs P k κ).op1 a A =
    (midRegs P k κ).op1 a A * outActProjMid P k κ π act
  rw [outActProjMid_eq_diag]
  ext ω₁ ω₂
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : (midRegs P k κ).op1 a A ω₁ ω₂ = 0
  · simp [h0]
  · have hact : outActiveSet P π ω₁.2.2 = outActiveSet P π ω₂.2.2 := by
      refine Finset.filter_congr fun i _ => ?_
      have hlink : ((midRegs P k κ).lens a).link ω₁ ω₂ ≠ none := by
        intro hn; exact h0 (by simp [TC.Regs.op1, TC.Lens.op_apply, hn])
      obtain ⟨⟨u₁, u₂⟩, hl⟩ := Option.ne_none_iff_exists'.mp hlink
      have ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff ((midRegs P k κ).lawful a)).mp hl
      rw [← hset]
      cases a with
      | out => simp [midRegs, midOutLens]
      | ref => simp [midRegs, TC.Regs.cfg_set_ref, refDataLens_set]
      | slotIn j =>
        by_cases hij : i = j
        · subst hij
          simp only [midRegs, TC.Regs.cfg_set_slotIn, TC.Lens.pi, Function.update_self]
          cases he : ω₁.2.2 i with
          | none => rfl
          | some x =>
            cases x with
            | inl l => cases l <;> cases hpat : P.pattern i <;>
                simp [TC.HasData.inField, LC.Lab1.inLens, slotTagLens, activeTagLens, hpat,
                  TC.Lens.sum, TC.Lens.empty]
            | inr l => cases l <;> cases hpat : P.pattern i <;>
                simp [TC.HasData.inField, LC.Lab1.inLens, slotTagLens, activeTagLens, hpat,
                  TC.Lens.sum, TC.Lens.empty]
        · simp [midRegs, TC.Regs.cfg_set_slotIn, TC.Lens.pi, Function.update_of_ne hij]
      | slotOut j =>
        by_cases hij : i = j
        · subst hij
          simp only [midRegs, TC.Regs.cfg_set_slotOut, TC.Lens.pi, Function.update_self]
          cases he : ω₁.2.2 i with
          | none => rfl
          | some x =>
            cases x with
            | inl l => cases l <;> cases hpat : P.pattern i <;>
                simp [TC.HasData.outField, LC.Lab1.outLens, slotTagLens, activeTagLens, hpat,
                  TC.Lens.sum, TC.Lens.empty]
            | inr l => cases l <;> cases hpat : P.pattern i <;>
                simp [TC.HasData.outField, LC.Lab1.outLens, slotTagLens, activeTagLens, hpat,
                  TC.Lens.sum, TC.Lens.empty]
        · simp [midRegs, TC.Regs.cfg_set_slotOut, TC.Lens.pi, Function.update_of_ne hij]
    rw [hact, mul_comm]

private theorem outActProjMid_commute_RsMid {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) (lam : ℝ) (s : Fin P.L) :
    Commute (outActProjMid P k κ π act) (RsMid P k κ π lam s) :=
  weightRAt_commute_of_commute (midRegs P k κ) (slotSet P (!π)) (midTagProjData P k κ)
    .out s lam
    (fun i => by
      change Commute (outActProjMid P k κ π act) (tagCProjMid P k κ i)
      rw [tagCProjMid_eq_diag]; exact outActProjMid_commute_diag P π act _)
    (fun a A => outActProjMid_commute_op1 P π act a A)

private theorem outActProjMid_commute_KtMid {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) (θ : ℝ) (t : Fin P.L) :
    Commute (outActProjMid P k κ π act) (KtMid P k κ π θ t) := by
  have hsum : Commute (outActProjMid P k κ π act)
      (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), LtMid P k κ j) :=
    (Commute.one_right _).add_right ((Commute.sum_right _ _ _ fun j _ =>
      ((by rw [tagPProjMid_eq_diag]; exact outActProjMid_commute_diag P π act _) :
          Commute (outActProjMid P k κ π act) (tagPProjMid P k κ j)).mul_right
        (commute_bellAt_of_commute_op1 (midRegs P k κ)
          (fun a A => outActProjMid_commute_op1 P π act a A) (by intro h; cases h))).smul_right _)
  exact commute_nonsing_inv hsum

private theorem braFO_mul_outActProjPsi {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (act : Finset (Fin P.L)) {s : Fin P.L} (hs : s ∉ slotSet P π) :
    braFO P k κ s * outActProjPsi P k κ π act = outActProjMid P k κ π act * braFO P k κ s := by
  have hL : outActProjPsi P k κ π act =
      Matrix.diagonal fun ω : PsiCfg P k κ =>
        if outActiveSet P π ω.2.2 = act then (1 : ℂ) else 0 := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [outActProjPsi, liftEnv, outActProjEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · by_cases h2 : ω₁.2.1 = ω₂.2.1
        · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
          simp [outActProjPsi, liftEnv, outActProjEnv, h, h1, h2, h3]
        · simp [outActProjPsi, liftEnv, outActProjEnv, h, h2]
      · simp [outActProjPsi, liftEnv, outActProjEnv, h, h1]
  rw [hL, outActProjMid_eq_diag]
  ext ω' ω
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : braFO P k κ s ω' ω = 0
  · simp [h]
  · simp only [braFO, Matrix.of_apply, ite_eq_right_iff, inv_eq_zero, Complex.ofReal_eq_zero,
      Real.sqrt_eq_zero', not_le, not_forall, not_and] at h
    obtain ⟨⟨_, _, _, hupd, _⟩, _⟩ := h
    have hfil : outActiveSet P π ω'.2.2 = outActiveSet P π ω.2.2 :=
      Finset.filter_congr fun i hi => by
        have his : i ≠ s := fun he => hs (he ▸ hi)
        rw [← hupd, Function.update_of_ne his]
    rw [hfil, mul_comm]

private theorem braPair_mul_outActProjMid_of_notMem {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {act : Finset (Fin P.L)} {t : Fin P.L} (ht : t ∈ slotSet P π) (hta : t ∉ act) :
    braPair P k κ t * outActProjMid P k κ π act = 0 := by
  rw [outActProjMid_eq_diag]
  ext ω'' ω'
  rw [Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases h : braPair P k κ t ω'' ω' = 0
  · simp [h]
  · simp only [braPair, Matrix.of_apply, ite_eq_right_iff, not_forall] at h
    have hact : outActiveSet P π ω'.2.2 ≠ act := by
      intro heq
      apply hta
      rw [← heq]
      refine Finset.mem_filter.mpr ⟨ht, ?_⟩
      obtain ⟨⟨_, _, _, _, hlab⟩, _⟩ := h
      cases hpat : P.pattern t <;> simp [hlab, slotLab, hpat, slotTagLens, TC.Lens.sum,
        activeTagLens]
    simp [hact]

private theorem braPair_mul_outActProjMid_apply_ne {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {act : Finset (Fin P.L)} {t : Fin P.L} (ht : t ∈ slotSet P π)
    (v : MidCfg P k κ → ℂ) (ω'' : RestCfg P k κ)
    (hne : outActiveSet P π ω''.2.2 ≠ act.erase t) :
    (braPair P k κ t *ᵥ (outActProjMid P k κ π act *ᵥ v)) ω'' = 0 := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ω' _ => ?_
  rw [outActProjMid_eq_diag, Matrix.mul_diagonal]
  by_cases h : braPair P k κ t ω'' ω' = 0
  · simp [h]
  · simp only [braPair, Matrix.of_apply, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨_, _, _, hupd, hlab⟩, _⟩ := h
    have her : (outActiveSet P π ω'.2.2).erase t = outActiveSet P π ω''.2.2 := by
      ext i
      simp only [Finset.mem_erase, outActiveSet, Finset.mem_filter]
      constructor
      · rintro ⟨hit, hiπ, hsome⟩
        exact ⟨hiπ, by rwa [← hupd, Function.update_of_ne hit]⟩
      · rintro ⟨hiπ, hsome⟩
        have hit : i ≠ t := fun he => by
          subst he; rw [← hupd, Function.update_self] at hsome; simp at hsome
        exact ⟨hit, hiπ, by rwa [← hupd, Function.update_of_ne hit] at hsome⟩
    have hneq : outActiveSet P π ω'.2.2 ≠ act := fun heq => hne (by rw [← her, heq])
    simp [hneq]

end LAppRetainedAux

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Product of the joint-outward sector projections over all dyadic right siblings of `S` (padded
to length `2^p`) on `LowEnv`. -/
def dyadProjEnv (S : Finset (Fin P.L)) (p : ℕ) : CMatrix (LowEnv P k κ) :=
  (dyadPairs p).foldl
    (fun M jr => M * (envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
      (dyadicRight S jr.1 jr.2))
    1

namespace LAppRetainedAux

private theorem dyadProjEnv_commute_factors {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (jr₁ jr₂ : ℕ × ℕ) :
    Commute
      ((envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr₁.1))
        (dyadicRight S jr₁.1 jr₁.2))
      ((envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr₂.1))
        (dyadicRight S jr₂.1 jr₂.2)) := by
  rcases dyadicRight_subset_or_disjoint S jr₁.1 jr₁.2 jr₂.1 jr₂.2 with h1 | h2 | h3
  · exact (envJointSites P k κ).sectorProj_commute_nested false false _ _ (Or.inl h1)
  · exact ((envJointSites P k κ).sectorProj_commute_nested false false _ _ (Or.inl h2)).symm
  · exact (envJointSites P k κ).sectorProj_commute_nested false false _ _ (Or.inr h3)

private theorem dyadProjEnv_isHermitian {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (p : ℕ) :
    (dyadProjEnv P k κ S p).IsHermitian :=
  foldl_isHermitian (dyadPairs p) _ 1 Matrix.isHermitian_one
    (fun _ _ => (envJointSites P k κ).sectorProj_isHermitian _ _ _)
    (fun a _ b _ => dyadProjEnv_commute_factors P S a b)
    (fun _ _ => Commute.one_left _)

private theorem dyadProjEnv_mul_self {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset (Fin P.L)) (p : ℕ) :
    dyadProjEnv P k κ S p * dyadProjEnv P k κ S p = dyadProjEnv P k κ S p :=
  foldl_mul_self (dyadPairs p) _ 1 (Matrix.one_mul 1)
    (fun _ _ => (envJointSites P k κ).sectorProj_mul_self _ _ _)
    (fun a _ b _ => dyadProjEnv_commute_factors P S a b)
    (fun _ _ => Commute.one_left _)

end LAppRetainedAux

variable (k κ) in
/-- `dyadProjEnv` lifted to `MidCfg`. -/
def dyadProjMid (S : Finset (Fin P.L)) (p : ℕ) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ
    ((1 : CMatrix (LC.Ref k)) ⊗ₖ dyadProjEnv P k κ S p)

theorem dyadProjMid_isHermitian (S : Finset (Fin P.L)) (p : ℕ) :
    (dyadProjMid P k κ S p).IsHermitian := by
  rw [dyadProjMid, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
    (LAppRetainedAux.dyadProjEnv_isHermitian P S p).eq]

theorem dyadProjMid_mul_self (S : Finset (Fin P.L)) (p : ℕ) :
    dyadProjMid P k κ S p * dyadProjMid P k κ S p = dyadProjMid P k κ S p := by
  simp only [dyadProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    LAppRetainedAux.dyadProjEnv_mul_self]

theorem dyadProjMid_le_one (S : Finset (Fin P.L)) (p : ℕ) :
    dyadProjMid P k κ S p ≤ 1 :=
  TC.isProj_le_one (dyadProjMid_isHermitian P S p) (dyadProjMid_mul_self P S p)

theorem dyadProjMid_mul_sectorProj (S : Finset (Fin P.L)) {p j r : ℕ}
    (hj : j ∈ Finset.range p) (hr : r ∈ Finset.range (2 ^ (p - 1 - j))) :
    midJointSectorProj P k κ (jointRow (2 ^ k) (2 ^ j)) (dyadicRight S j r) *
        dyadProjMid P k κ S p =
      dyadProjMid P k κ S p := by
  have hmem : (j, r) ∈ dyadPairs p := by
    rw [dyadPairs, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj),
      List.mem_map.mpr ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), rfl⟩⟩
  have hE : (envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ j))
        (dyadicRight S j r) * dyadProjEnv P k κ S p =
      dyadProjEnv P k κ S p :=
    LAppRetainedAux.foldl_absorb_left (dyadPairs p)
      (fun jr => (envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
        (dyadicRight S jr.1 jr.2))
      1 (j, r) hmem
      ((envJointSites P k κ).sectorProj_mul_self _ _ _)
      (fun a _ => LAppRetainedAux.dyadProjEnv_commute_factors P S (j, r) a)
      (Commute.one_right _)
  simp only [midJointSectorProj, dyadProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE]

theorem braFO_mul_liftEnv_dyadProj {s : Fin P.L} {S : Finset (Fin P.L)} (hs : s ∉ S) (p : ℕ) :
    braFO P k κ s * liftEnv P k κ (dyadProjEnv P k κ S p) =
      dyadProjMid P k κ S p * braFO P k κ s := by
  suffices h : ∀ (l : List (ℕ × ℕ)) (init : CMatrix (LowEnv P k κ)),
      braFO P k κ s * liftEnv P k κ init =
        ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ init)) *
          braFO P k κ s →
      braFO P k κ s * liftEnv P k κ
        (l.foldl (fun M jr => M * (envJointSites P k κ).sectorProj false
          (jointRow (2 ^ k) (2 ^ jr.1)) (dyadicRight S jr.1 jr.2)) init) =
      ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ
        l.foldl (fun M jr => M * (envJointSites P k κ).sectorProj false
          (jointRow (2 ^ k) (2 ^ jr.1)) (dyadicRight S jr.1 jr.2)) init)) * braFO P k κ s from
    h (dyadPairs p) 1 (by
      rw [LAppRetainedAux.liftEnv_one, Matrix.mul_one, Matrix.one_kronecker_one,
        Matrix.one_kronecker_one, Matrix.one_mul])
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons jr tl ih =>
    intro init hinit
    simp only [List.foldl_cons]
    refine ih _ ?_
    set F := (envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
      (dyadicRight S jr.1 jr.2)
    have hhs : s ∉ dyadicRight S jr.1 jr.2 := fun hmem => hs (dyadicSlotSet_subset S _ _ hmem)
    rw [LAppRetainedAux.liftEnv_mul_eq, ← Matrix.mul_assoc, hinit, Matrix.mul_assoc,
      braFO_mul_liftEnv_joint P hhs, ← Matrix.mul_assoc]
    simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, F]

theorem dyadProjMid_commute_outActProjMid (S : Finset (Fin P.L)) (p : ℕ) (π : Bool)
    (act : Finset (Fin P.L)) :
    Commute (dyadProjMid P k κ S p) (outActProjMid P k κ π act) := by
  have hE : Commute (dyadProjEnv P k κ S p) (outActProjEnv P k κ π act) :=
    LAppRetainedAux.foldl_commute (dyadPairs p) _ _ 1 (Commute.one_left _) fun jr _ =>
      LAppRetainedAux.envJointSites_sectorProj_commute_outAct P _ _ π act
  change dyadProjMid P k κ S p * outActProjMid P k κ π act =
    outActProjMid P k κ π act * dyadProjMid P k κ S p
  simp only [dyadProjMid, outActProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hE.eq]

theorem dyadProjMid_commute_op1_out (S : Finset (Fin P.L)) (p : ℕ) (A : CMatrix (TC.Dat k)) :
    Commute (dyadProjMid P k κ S p) ((midRegs P k κ).op1 .out A) := by
  change dyadProjMid P k κ S p * (midRegs P k κ).op1 .out A =
    (midRegs P k κ).op1 .out A * dyadProjMid P k κ S p
  rw [dyadProjMid, midRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

theorem dyadProjMid_commute_op1_ref (S : Finset (Fin P.L)) (p : ℕ) (A : CMatrix (TC.Dat k)) :
    Commute (dyadProjMid P k κ S p) ((midRegs P k κ).op1 .ref A) := by
  change dyadProjMid P k κ S p * (midRegs P k κ).op1 .ref A =
    (midRegs P k κ).op1 .ref A * dyadProjMid P k κ S p
  rw [dyadProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
    TC.Regs.refEnv_op1_ref]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem dyadProjMid_commute_RsMid {S : Finset (Fin P.L)} {π : Bool} {s : Fin P.L}
    (hS : S ⊆ slotSet P π) (p : ℕ) (lam : ℝ) :
    Commute (dyadProjMid P k κ S p) (RsMid P k κ π lam s) := by
  suffices h : ∀ (l : List (ℕ × ℕ)) (init : CMatrix (LowEnv P k κ)),
      Commute ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ init))
        (RsMid P k κ π lam s) →
      Commute ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ
        l.foldl (fun M jr => M * (envJointSites P k κ).sectorProj false
          (jointRow (2 ^ k) (2 ^ jr.1)) (dyadicRight S jr.1 jr.2)) init))
        (RsMid P k κ π lam s) from
    h (dyadPairs p) 1 (by
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]; exact Commute.one_left _)
  intro l
  induction l with
  | nil => intro init hi; exact hi
  | cons jr tl ih =>
    intro init hi
    simp only [List.foldl_cons]
    refine ih _ ?_
    have hEq : (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ
        (init * (envJointSites P k κ).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
          (dyadicRight S jr.1 jr.2))) =
      ((1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ init)) *
        midJointSectorProj P k κ (jointRow (2 ^ k) (2 ^ jr.1)) (dyadicRight S jr.1 jr.2) := by
      simp only [midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hEq]
    exact hi.mul_left
      (midJointSectorProj_commute_RsMid P ((dyadicSlotSet_subset S _ _).trans hS) _ lam)

namespace LAppRetainedAux

private theorem outActProjMid_mul_KtMid_eq_weightK_of_nonneg {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {π : Bool} {act : Finset (Fin P.L)} (hact : act ⊆ slotSet P π) {θ : ℝ} (hθ : 0 ≤ θ)
    (t : Fin P.L) :
    outActProjMid P k κ π act * KtMid P k κ π θ t =
      outActProjMid P k κ π act * weightK (midRegs P k κ) (tagPProjMid P k κ) act θ t := by
  set A := 1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), LtMid P k κ j
  set B := 1 + (θ : ℂ) • ∑ j ∈ act.filter (· < t), LtMid P k κ j
  have hzero : ∀ j ∈ slotSet P π, j ∉ act →
      outActProjMid P k κ π act * tagPProjMid P k κ j = 0 := by
    intro j hj hja
    rw [outActProjMid_eq_diag, tagPProjMid_eq_diag, Matrix.diagonal_mul_diagonal]
    ext ω₁ ω₂; rw [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases h : ω₁ = ω₂
    · subst h; rw [if_pos rfl]
      by_cases ho : outActiveSet P π ω₁.2.2 = act
      · have hnp : ¬ (isSlotTagP P j (ω₁.2.2 j) = true) := by
          intro hp; apply hja; rw [← ho]
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          obtain ⟨i, u, he⟩ := (isSlotTagP_eq_true_iff P j (ω₁.2.2 j)).mp hp
          cases hpat : P.pattern j <;> simp [he, slotLab, hpat, slotTagLens, TC.Lens.sum,
            activeTagLens]
        simp [ho, hnp]
      · simp [ho]
    · simp [h]
  have hAB : outActProjMid P k κ π act * A = outActProjMid P k κ π act * B := by
    simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sum]
    congr 2
    have hsub : act.filter (· < t) ⊆ (slotSet P π).filter (· < t) :=
      Finset.filter_subset_filter _ hact
    refine (Finset.sum_subset hsub fun j hj hja => ?_).symm
    have hja' : j ∉ act := fun hm => hja (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hj).2⟩)
    rw [LtMid, weightL, ← Matrix.mul_assoc, hzero j (Finset.mem_filter.mp hj).1 hja',
      Matrix.zero_mul]
  have hA_unit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ =>
        weightL_posSemidef _ _ (midTagProjData P k κ).tagP_isHermitian
          (midTagProjData P k κ).tagP_mul_self (midTagProjData P k κ).tagP_commute_op1 j) hθ).isUnit
  have hB_unit : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ =>
        weightL_posSemidef _ _ (midTagProjData P k κ).tagP_isHermitian
          (midTagProjData P k κ).tagP_mul_self (midTagProjData P k κ).tagP_commute_op1 j) hθ).isUnit
  have hcomm_B : Commute (outActProjMid P k κ π act) B :=
    (Commute.one_right _).add_right ((Commute.sum_right _ _ _ fun j _ =>
      ((by rw [tagPProjMid_eq_diag]; exact outActProjMid_commute_diag P π act _) :
          Commute (outActProjMid P k κ π act) (tagPProjMid P k κ j)).mul_right
        (commute_bellAt_of_commute_op1 (midRegs P k κ)
          (fun a M => outActProjMid_commute_op1 P π act a M) (by intro h; cases h))).smul_right _)
  calc outActProjMid P k κ π act * A⁻¹
      = (outActProjMid P k κ π act * (B * B⁻¹)) * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv B hB_unit, Matrix.mul_one]
    _ = outActProjMid P k κ π act * (B⁻¹ * B) * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv B hB_unit, Matrix.nonsing_inv_mul B hB_unit]
    _ = B⁻¹ * (outActProjMid P k κ π act * B) * A⁻¹ := by
        rw [← Matrix.mul_assoc (outActProjMid P k κ π act) B⁻¹ B,
          (commute_nonsing_inv hcomm_B).eq, Matrix.mul_assoc B⁻¹]
    _ = B⁻¹ * (outActProjMid P k κ π act * A) * A⁻¹ := by rw [hAB]
    _ = B⁻¹ * outActProjMid P k κ π act := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = outActProjMid P k κ π act * B⁻¹ := (commute_nonsing_inv hcomm_B).symm.eq

end LAppRetainedAux

/-- On the activation slice `act ⊆ slotSet P π`, `KtMid` agrees with `weightK` on `act`. -/
theorem outActProjMid_mul_KtMid_eq_weightK {π : Bool} {act : Finset (Fin P.L)}
    (hact : act ⊆ slotSet P π) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    outActProjMid P k κ π act * KtMid P k κ π θ t =
      outActProjMid P k κ π act * weightK (midRegs P k κ) (tagPProjMid P k κ) act θ t :=
  LAppRetainedAux.outActProjMid_mul_KtMid_eq_weightK_of_nonneg P hact hθ t

namespace LAppRetainedAux

private def eraseSlot {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (L' : ℕ) (hL : P.L = L' + 1) (j : Fin (L' + 1)) : TC.Protocol D In Out where
  L := L'
  pattern i := P.pattern (Fin.cast hL.symm (j.succAbove i))
  Mem := P.Mem
  Junk := P.Junk
  pre := if j.val = 0 then P.mid (Fin.cast hL.symm j) * P.pre else P.pre
  pre_iso := by
    split_ifs
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P.mid _)ᴴ,
        P.mid_isometry, Matrix.one_mul, P.pre_iso]
    · exact P.pre_iso
  mid i :=
    if i.val + 1 = j.val then
      P.mid (Fin.cast hL.symm j) * P.mid (Fin.cast hL.symm (j.succAbove i))
    else
      P.mid (Fin.cast hL.symm (j.succAbove i))
  mid_unitary i := by
    split_ifs
    · exact Submonoid.mul_mem _ (P.mid_unitary _) (P.mid_unitary _)
    · exact P.mid_unitary _
  post := P.post
  post_iso := P.post_iso

private theorem eraseSlot_prefixOp_eq {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L' : ℕ) (hL : P.L = L' + 1) (j : Fin (L' + 1))
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k (TC.Dat k))
    (hj : P.pattern (Fin.cast hL.symm j) = true)
    (e' : Fin L' → LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) :
    let VA := TC.krausOf (LC.boxA1 S pA ηA θ).iso
    let VB := TC.krausOf (LC.boxB1 S pB ηB r θ).iso
    let Q := eraseSlot P L' hL j
    let e : Fin P.L → LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k) :=
      fun s => j.insertNth (α := fun _ => LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k))
        (Sum.inr LC.Lab1.idle) e' (Fin.cast hL s)
    P.prefixOp VA VB e P.L * P.pre =
      (Real.sqrt (1 - r) : ℂ) • (Q.prefixOp VA VB e' Q.L * Q.pre) := by
  intro VA VB Q e
  have hstep_idle :
      P.stepOp VA VB (Fin.cast hL.symm j) (e (Fin.cast hL.symm j)) =
        (Real.sqrt (1 - r) : ℂ) • (P.mid (Fin.cast hL.symm j)) := by
    have hej : e (Fin.cast hL.symm j) = Sum.inr .idle := by
      simp [e, Fin.insertNth_apply_same]
    rw [TC.Protocol.stepOp, TC.Protocol.slotKraus, hj, hej, TC.Protocol.boxKraus_true_inr]
    change P.mid _ * ((LC.boxB1 S pB ηB r θ).kraus .idle ⊗ₖ (1 : CMatrix P.Mem)) = _
    rw [LC.boxB1, LC.kraus_box1_idle, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      Matrix.mul_smul, Matrix.mul_one]
  have hstep_eq : ∀ i : Fin L',
      P.slotKraus VA VB (Fin.cast hL.symm (j.succAbove i))
          (e (Fin.cast hL.symm (j.succAbove i))) =
        Q.slotKraus VA VB i (e' i) := by
    intro i
    have hei : e (Fin.cast hL.symm (j.succAbove i)) = e' i := by
      simp [e, Fin.insertNth_apply_succAbove]
    rw [TC.Protocol.slotKraus, TC.Protocol.slotKraus, hei]
    rfl
  have hlt : ∀ t : ℕ, t < j.val → t ≤ L' → j.val ≠ 0 →
      P.prefixOp VA VB e t * P.pre = Q.prefixOp VA VB e' t * Q.pre := by
    intro t ht htL hj0
    induction t with
    | zero =>
      rw [TC.Protocol.prefixOp_zero, TC.Protocol.prefixOp_zero, Matrix.one_mul, Matrix.one_mul]
      change P.pre = if j.val = 0 then _ else P.pre
      rw [if_neg hj0]
    | succ t ih =>
      have ht_lt : t < j.val := Nat.lt_of_succ_lt ht
      have ht_ltL : t < L' := Nat.lt_of_succ_le htL
      have ht_ltP : t < P.L := by omega
      have hsucc : j.succAbove ⟨t, ht_ltL⟩ = ⟨t, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt j ⟨t, ht_ltL⟩ (Fin.lt_def.mpr ht_lt)
      have hcast : Fin.cast hL.symm (j.succAbove ⟨t, ht_ltL⟩) = ⟨t, ht_ltP⟩ := by
        ext; simp [hsucc]
      have hmid : Q.mid ⟨t, ht_ltL⟩ = P.mid ⟨t, ht_ltP⟩ := by
        change (if t + 1 = j.val then _ else P.mid (Fin.cast hL.symm (j.succAbove ⟨t, ht_ltL⟩))) =
          P.mid ⟨t, ht_ltP⟩
        rw [if_neg (by omega), hcast]
      rw [P.prefixOp_succ VA VB e ht_ltP, Q.prefixOp_succ VA VB e' ht_ltL,
        Matrix.mul_assoc, Matrix.mul_assoc, ih ht_lt (Nat.le_of_lt ht_ltL)]
      congr 1; simp only [TC.Protocol.stepOp, hmid, ← hcast, hstep_eq]
      rfl
  have hmid_eq : P.prefixOp VA VB e (j.val + 1) * P.pre =
      (Real.sqrt (1 - r) : ℂ) • (Q.prefixOp VA VB e' j.val * Q.pre) := by
    have hj_ltP : j.val < P.L := by omega
    rw [P.prefixOp_succ VA VB e hj_ltP,
      show (⟨j.val, hj_ltP⟩ : Fin P.L) = Fin.cast hL.symm j by ext; simp,
      hstep_idle, Matrix.mul_assoc, Matrix.smul_mul]
    congr 1
    by_cases hj0 : j.val = 0
    · rw [hj0, TC.Protocol.prefixOp_zero, TC.Protocol.prefixOp_zero,
        Matrix.one_mul P.pre, Matrix.one_mul Q.pre]
      simp only [Q, eraseSlot, hj0, ↓reduceIte]
    · set m := j.val - 1
      have hjm : j.val = m + 1 := by omega
      have hm_ltL : m < L' := by omega
      have hm_ltQ : m < Q.L := hm_ltL
      have hm_ltP : m < P.L := by omega
      have hsucc : j.succAbove ⟨m, hm_ltL⟩ = ⟨m, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt j ⟨m, hm_ltL⟩ (Fin.lt_def.mpr (by change m < j.val; omega))
      have hcast : Fin.cast hL.symm (j.succAbove ⟨m, hm_ltL⟩) = ⟨m, hm_ltP⟩ := by
        ext; simp [hsucc]
      have hQmid : Q.mid ⟨m, hm_ltL⟩ = P.mid (Fin.cast hL.symm j) * P.mid ⟨m, hm_ltP⟩ := by
        change (if m + 1 = j.val then P.mid (Fin.cast hL.symm j) * P.mid (Fin.cast hL.symm (j.succAbove ⟨m, hm_ltL⟩)) else _) = _
        rw [if_pos (by omega), hcast]
      rw [hjm, P.prefixOp_succ VA VB e hm_ltP, Q.prefixOp_succ VA VB e' hm_ltQ,
        Matrix.mul_assoc, Matrix.mul_assoc, hlt m (by omega) (by omega) hj0]
      simp only [TC.Protocol.stepOp, hQmid, ← Matrix.mul_assoc, ← hcast, hstep_eq]
      exact (Matrix.mul_assoc _ _ _).symm
  have hge : ∀ d : ℕ, j.val + d ≤ L' →
      P.prefixOp VA VB e (j.val + 1 + d) * P.pre =
        (Real.sqrt (1 - r) : ℂ) • (Q.prefixOp VA VB e' (j.val + d) * Q.pre) := by
    intro d hd
    induction d with
    | zero => simpa using hmid_eq
    | succ d ih =>
      have hjd_ltL : j.val + d < L' := by omega
      have hjd_ltP : j.val + 1 + d < P.L := by omega
      have hsucc : j.succAbove ⟨j.val + d, hjd_ltL⟩ = ⟨j.val + d + 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]; · ext; simp
        · exact Fin.le_def.mpr (by change j.val ≤ j.val + d; omega)
      have hcast : Fin.cast hL.symm (j.succAbove ⟨j.val + d, hjd_ltL⟩) =
          ⟨j.val + 1 + d, hjd_ltP⟩ := by ext; simp [hsucc]; omega
      have hQmid : Q.mid ⟨j.val + d, hjd_ltL⟩ = P.mid ⟨j.val + 1 + d, hjd_ltP⟩ := by
        change (if j.val + d + 1 = j.val then _ else P.mid (Fin.cast hL.symm (j.succAbove ⟨j.val + d, hjd_ltL⟩))) = _
        rw [if_neg (by omega), hcast]
      rw [show j.val + 1 + (d + 1) = (j.val + 1 + d) + 1 by omega,
        show j.val + (d + 1) = (j.val + d) + 1 by omega,
        P.prefixOp_succ VA VB e hjd_ltP, Q.prefixOp_succ VA VB e' hjd_ltL,
        Matrix.mul_assoc, Matrix.mul_assoc, ih (by omega)]
      have hstep_d : P.stepOp VA VB ⟨j.val + 1 + d, hjd_ltP⟩ (e ⟨j.val + 1 + d, hjd_ltP⟩) =
          Q.stepOp VA VB ⟨j.val + d, hjd_ltL⟩ (e' ⟨j.val + d, hjd_ltL⟩) := by
        simp only [TC.Protocol.stepOp, hQmid, ← hcast, hstep_eq]; rfl
      rw [hstep_d]
      change Q.stepOp VA VB ⟨j.val + d, hjd_ltL⟩ (e' ⟨j.val + d, hjd_ltL⟩) *
            ((Real.sqrt (1 - r) : ℂ) • (Q.prefixOp VA VB e' (j.val + d) * Q.pre)) =
          (Real.sqrt (1 - r) : ℂ) •
            (Q.stepOp VA VB ⟨j.val + d, hjd_ltL⟩ (e' ⟨j.val + d, hjd_ltL⟩) *
              (Q.prefixOp VA VB e' (j.val + d) * Q.pre))
      ext a b; simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
  have hfin := hge (L' - j.val) (by omega)
  rwa [show j.val + 1 + (L' - j.val) = P.L by omega,
    show j.val + (L' - j.val) = Q.L by change j.val + (L' - j.val) = L'; omega] at hfin

private theorem final_eraseSlot_idle {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L' : ℕ) (hL : P.L = L' + 1) (j : Fin (L' + 1))
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k (TC.Dat k))
    (hj : P.pattern (Fin.cast hL.symm j) = true)
    (ψ_in : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    (o : (Fin 2 × Fin D) × P.Junk) (ref : LC.Ref k)
    (e : LowEnv P k (TC.Dat k)) (hej : e (Fin.cast hL.symm j) = some (Sum.inr .idle)) :
    LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ_in (o, ref, e) =
      (Real.sqrt (1 - r) : ℂ) *
        LC.final (eraseSlot P L' hL j) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ_in
          (o, ref, fun i => e (Fin.cast hL.symm (j.succAbove i))) := by
  by_cases hnone : ∃ s : Fin P.L, e s = none
  · obtain ⟨s, hs⟩ := hnone
    have hsj : s ≠ Fin.cast hL.symm j := fun he => by rw [he, hej] at hs; cases hs
    have hcast_ne : Fin.cast hL s ≠ j := fun he => hsj (by ext; simpa using congrArg Fin.val he)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hcast_ne
    have hs' : e (Fin.cast hL.symm (j.succAbove i)) = none := by
      have : Fin.cast hL.symm (j.succAbove i) = s := by ext; simpa using congrArg Fin.val hi
      rwa [this]
    rw [LC.final_apply_of_eq_none _ _ _ _ hs, LC.final_apply_of_eq_none _ _ _ _ (j := i) hs',
      mul_zero]
  · push_neg at hnone
    let f : Fin P.L → LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k) :=
      fun s => (e s).get (Option.isSome_iff_ne_none.mpr (hnone s))
    have hf : e = fun s => some (f s) := by funext s; simp [f]
    let f' : Fin L' → LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k) :=
      fun i => f (Fin.cast hL.symm (j.succAbove i))
    have hf' : (fun i => e (Fin.cast hL.symm (j.succAbove i))) = fun i => some (f' i) := by
      funext i; rw [hf]
    have hins : f = fun s =>
        j.insertNth (α := fun _ => LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k))
          (Sum.inr LC.Lab1.idle) f' (Fin.cast hL s) := by
      funext s
      by_cases hs : Fin.cast hL s = j
      · have hs' : s = Fin.cast hL.symm j := by ext; simpa using congrArg Fin.val hs
        rw [hs, Fin.insertNth_apply_same, hs']
        have := congrFun hf (Fin.cast hL.symm j)
        rw [hej] at this; exact Option.some.inj this.symm
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hs
        rw [← hi, Fin.insertNth_apply_succAbove]
        have : Fin.cast hL.symm (j.succAbove i) = s := by ext; simpa using congrArg Fin.val hi
        simp [f', this]
    conv_lhs => rw [hf]
    rw [LC.final_apply_some]
    have hrhs : (o, ref, fun i : Fin (eraseSlot P L' hL j).L => e (Fin.cast hL.symm (j.succAbove i))) =
        ((o.1, o.2), ref, fun i : Fin (eraseSlot P L' hL j).L => some (f' i)) :=
      Prod.ext rfl (Prod.ext rfl (funext fun i => congrFun hf' i))
    rw [show LC.final (eraseSlot P L' hL j) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ_in
          (o, ref, fun i => e (Fin.cast hL.symm (j.succAbove i))) =
        LC.final (eraseSlot P L' hL j) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ_in
          ((o.1, o.2), ref, fun i => some (f' i)) from congrArg _ hrhs]
    rw [LC.final_apply_some (P := eraseSlot P L' hL j) (e := f') (o := o.1) (z := o.2) (r := ref),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]; congr 1
    have hpre := eraseSlot_prefixOp_eq P L' hL j S pA ηA pB ηB r θ hj f'
    rw [← hins] at hpre
    have hk : P.kraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
          (f, o.2) o.1 i =
        (Real.sqrt (1 - r) : ℂ) *
          (eraseSlot P L' hL j).kraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
            (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) (f', o.2) o.1 i := by
      simp only [TC.Protocol.kraus_apply, TC.Protocol.pathOp, Matrix.mul_assoc]
      change (TC.krausOf P.post o.2 * (P.prefixOp _ _ f P.L * P.pre)) o.1 i = _
      rw [hpre]
      let M : Matrix (Fin 2 × Fin D) (Fin D × P.Mem) ℂ := TC.krausOf P.post o.2
      let N : Matrix (Fin D × P.Mem) (Fin 2 × Fin D) ℂ :=
        (eraseSlot P L' hL j).prefixOp (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
          (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) f' (eraseSlot P L' hL j).L *
        (eraseSlot P L' hL j).pre
      change (M * ((Real.sqrt (1 - r) : ℂ) • N)) o.1 i = (Real.sqrt (1 - r) : ℂ) * (M * N) o.1 i
      simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
    exact hk

private theorem final_allActive_eq_scale {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k (TC.Dat k))
    (ψ_in : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    (o : (Fin 2 × Fin D) × P.Junk) (ref : LC.Ref k) (e : LowEnv P k (TC.Dat k))
    (hact : outActiveSet P true e = slotSet P true) :
    LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso ψ_in (o, ref, e) =
      ((Real.sqrt r : ℂ) ^ (slotSet P true).card) *
        LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB 1 θ).iso ψ_in (o, ref, e) := by
  by_cases hnone : ∃ s : Fin P.L, e s = none
  · obtain ⟨s, hs⟩ := hnone
    rw [LC.final_apply_of_eq_none _ _ _ _ hs, LC.final_apply_of_eq_none _ _ _ _ hs, mul_zero]
  · push_neg at hnone
    let f : Fin P.L → LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k) :=
      fun s => (e s).get (Option.isSome_iff_ne_none.mpr (hnone s))
    have hf : e = fun s => some (f s) := by funext s; simp [f]
    have hne_idle : ∀ s ∈ slotSet P true, ∀ l, f s = Sum.inr l → l ≠ .idle := by
      intro s hs l hfl hidle; subst hidle
      have hmem : s ∈ outActiveSet P true e := by rw [hact]; exact hs
      have hpat := mem_slotSet.mp hs
      have hs' := (Finset.mem_filter.mp hmem).2
      rw [hf] at hs'; simp [hfl, slotTagLens, hpat, TC.Lens.sum, activeTagLens] at hs'
    have hpref : ∀ t : ℕ, t ≤ P.L →
        P.prefixOp (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) f t =
          ((Real.sqrt r : ℂ) ^ ((slotSet P true).filter fun s => s.val < t).card) •
            P.prefixOp (TC.krausOf (LC.boxA1 S pA ηA θ).iso) (TC.krausOf (LC.boxB1 S pB ηB 1 θ).iso) f t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [P.prefixOp_succ _ _ f (by omega), P.prefixOp_succ _ _ f (by omega), ih (by omega),
          Matrix.mul_smul]
        by_cases hpat : P.pattern ⟨t, by omega⟩ = true
        · have hmem : (⟨t, by omega⟩ : Fin P.L) ∈ slotSet P true := mem_slotSet.mpr hpat
          have hfil : ((slotSet P true).filter fun s => s.val < t + 1) =
              insert ⟨t, by omega⟩ ((slotSet P true).filter fun s => s.val < t) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hs, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact Or.inr ⟨hs, h⟩
              · exact Or.inl (Fin.ext h)
            · rintro (rfl | ⟨hs, hlt⟩)
              · exact ⟨hmem, Nat.lt_succ_self t⟩
              · exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
          have hnot : (⟨t, by omega⟩ : Fin P.L) ∉ (slotSet P true).filter fun s => s.val < t := by
            simp
          rw [hfil, Finset.card_insert_of_notMem hnot, pow_succ, mul_comm _ (Real.sqrt r : ℂ)]
          cases hft : f ⟨t, by omega⟩ with
          | inl l =>
            simp [TC.Protocol.stepOp, TC.Protocol.slotKraus, hpat]
          | inr l =>
            have hl := hne_idle ⟨t, by omega⟩ hmem l hft
            rw [TC.Protocol.stepOp, TC.Protocol.stepOp, TC.Protocol.slotKraus, TC.Protocol.slotKraus,
              hpat, TC.Protocol.boxKraus_true_inr, TC.Protocol.boxKraus_true_inr]
            rw [show TC.krausOf (LC.boxB1 S pB ηB r θ).iso l = (LC.boxB1 S pB ηB r θ).kraus l from rfl,
              show TC.krausOf (LC.boxB1 S pB ηB 1 θ).iso l = (LC.boxB1 S pB ηB 1 θ).kraus l from rfl,
              LC.boxB1, LC.boxB1,
              LC.kraus_box1_of_ne_idle (S := S) (p := pB) (η := ηB) (r := r)
                (X := θ.Yh) (Z := Matrix.UnitaryGroup.transpose θ.Zh) (T := θ.VB) hl,
              Matrix.smul_kronecker, mul_smul_comm, smul_mul_assoc, smul_smul]
            congr 1; ring
        · have hfil : ((slotSet P true).filter fun s => s.val < t + 1) =
              ((slotSet P true).filter fun s => s.val < t) := by
            ext s; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hs, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact ⟨hs, h⟩
              · exfalso
                have hseq : s = ⟨t, by omega⟩ := Fin.ext h
                rw [hseq] at hs
                exact hpat (mem_slotSet.mp hs)
            · rintro ⟨hs, hlt⟩; exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
          rw [hfil]
          have hpatF : P.pattern ⟨t, by omega⟩ = false := Bool.eq_false_iff.mpr hpat
          cases f ⟨t, by omega⟩ <;> simp [TC.Protocol.stepOp, TC.Protocol.slotKraus, hpatF,
            TC.Protocol.boxKraus]
    have hfin := hpref P.L le_rfl
    have hfil_all : ((slotSet P true).filter fun s => s.val < P.L) = slotSet P true :=
      Finset.filter_true_of_mem fun s _ => s.isLt
    rw [hfil_all] at hfin
    rw [hf, LC.final_apply_some, LC.final_apply_some, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]; congr 1
    simp only [TC.Protocol.kraus_apply, TC.Protocol.pathOp, hfin, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

private theorem nullProj_block_diag {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α ≃ β × γ) (A : CMatrix α) (A' : CMatrix γ) (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hblock : ∀ x y : α, A x y = if (e x).1 = (e y).1 then A' (e x).2 (e y).2 else 0) :
    ∀ x y : α, nullProj A x y = if (e x).1 = (e y).1 then nullProj A' (e x).2 (e y).2 else 0 := by
  let Q : CMatrix α := Matrix.of fun x y => if (e x).1 = (e y).1 then nullProj A' (e x).2 (e y).2 else 0
  have hQh : Q.IsHermitian := by
    ext x y; simp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : (e x).1 = (e y).1
    · rw [if_pos h.symm, if_pos h]; exact congrFun (congrFun (nullProj_isHermitian A').eq _) _
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hQp : Q * Q = Q := by
    ext x y; simp only [Q, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases h : (e x).1 = (e y).1
    · rw [if_pos h, Finset.sum_eq_single (e x).1]
      · simp only [Equiv.apply_symm_apply, h, ↓reduceIte]
        have := congrFun (congrFun (nullProj_mul_self A') (e x).2) (e y).2
        simpa [Matrix.mul_apply] using this
      · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [Equiv.apply_symm_apply, Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      simp only [Equiv.apply_symm_apply]
      by_cases h1 : (e x).1 = b
      · have h2 : b ≠ (e y).1 := fun h2 => h (h1.trans h2); simp [h2]
      · simp [h1]
  have hker : ∀ v : α → ℂ, A *ᵥ v = 0 ↔ Q *ᵥ v = v := by
    intro v
    have hAv : ∀ x : α, (A *ᵥ v) x = (A' *ᵥ fun c => v (e.symm ((e x).1, c))) (e x).2 := by
      intro x; simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e x).1]
      · refine Finset.sum_congr rfl fun c _ => by simp [hblock, Equiv.apply_symm_apply]
      · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [hblock, Equiv.apply_symm_apply, Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hQv : ∀ x : α, (Q *ᵥ v) x = (nullProj A' *ᵥ fun c => v (e.symm ((e x).1, c))) (e x).2 := by
      intro x; simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e x).1]
      · refine Finset.sum_congr rfl fun c _ => by simp [Q, Equiv.apply_symm_apply]
      · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [Q, Equiv.apply_symm_apply, Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    constructor
    · intro h0; funext x; rw [hQv]
      have hz : A' *ᵥ (fun c => v (e.symm ((e x).1, c))) = 0 := by
        funext c; have := congrFun h0 (e.symm ((e x).1, c))
        rw [hAv, Equiv.apply_symm_apply] at this; exact this
      have := (nullProj_mulVec_eq_self_iff hA' _).mpr hz
      simpa [Equiv.symm_apply_apply] using congrFun this (e x).2
    · intro hq; funext x; rw [hAv]
      have hz : nullProj A' *ᵥ (fun c => v (e.symm ((e x).1, c))) =
          fun c => v (e.symm ((e x).1, c)) := by
        funext c; have := congrFun hq (e.symm ((e x).1, c))
        rw [hQv, Equiv.apply_symm_apply] at this; exact this
      have := (nullProj_mulVec_eq_self_iff hA' _).mp hz
      exact congrFun this (e x).2
  have h1 : nullProj A * Q = Q := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact (nullProj_mulVec_eq_self_iff hA _).mpr ((hker _).mpr (by
      rw [Matrix.mulVec_mulVec, hQp]))
  have h2 : Q * nullProj A = nullProj A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact (hker _).mp (by
      rw [Matrix.mulVec_mulVec, show A * nullProj A = 0 from mul_nullProj A, Matrix.zero_mulVec])
  have h3 : Q * nullProj A = Q := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hQh.eq, (nullProj_isHermitian A).eq] at this
  have hEq : nullProj A = Q := h2.symm.trans h3
  intro x y; rw [hEq]; rfl

private theorem sectorProj_eraseSlot {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L' : ℕ) (hL : P.L = L' + 1) (j : Fin (L' + 1))
    (sites : Finset (Fin P.L)) (hsj : Fin.cast hL.symm j ∉ sites) (a : ℕ)
    (e₁ e₂ : LowEnv P k (TC.Dat k)) (hpat : P.pattern (Fin.cast hL.symm j) = true)
    (h12 : e₁ (Fin.cast hL.symm j) = e₂ (Fin.cast hL.symm j)) :
    let Q := eraseSlot P L' hL j
    let sites' : Finset (Fin L') := Finset.univ.filter fun i => Fin.cast hL.symm (j.succAbove i) ∈ sites
    (envJointSites P k (TC.Dat k)).sectorProj false a sites e₁ e₂ =
      (envJointSites Q k (TC.Dat k)).sectorProj false a sites'
        (fun i => e₁ (Fin.cast hL.symm (j.succAbove i)))
        (fun i => e₂ (Fin.cast hL.symm (j.succAbove i))) := by
  intro Q sites'
  let eqv : LowEnv P k (TC.Dat k) ≃ Option (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) ×
      LowEnv Q k (TC.Dat k) :=
    { toFun := fun e => (e (Fin.cast hL.symm j), fun i => e (Fin.cast hL.symm (j.succAbove i)))
      invFun := fun p s => j.insertNth
        (α := fun _ => Option (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k))) p.1 p.2 (Fin.cast hL s)
      left_inv := fun e => by
        funext s
        by_cases hs : Fin.cast hL s = j
        · have hs' : s = Fin.cast hL.symm j := by ext; simpa using congrArg Fin.val hs
          dsimp only
          rw [hs, Fin.insertNth_apply_same, hs']
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hs
          dsimp only
          rw [← hi, Fin.insertNth_apply_succAbove]
          congr 1; ext; simpa using congrArg Fin.val hi
      right_inv := fun ⟨o, e'⟩ => by
        apply Prod.ext
        · dsimp only; rw [show Fin.cast hL (Fin.cast hL.symm j) = j by ext; simp,
            Fin.insertNth_apply_same]
        · funext i; dsimp only
          rw [show Fin.cast hL (Fin.cast hL.symm (j.succAbove i)) = j.succAbove i by ext; simp,
            Fin.insertNth_apply_succAbove] }
  have hN_block : ∀ x y : LowEnv P k (TC.Dat k),
      (envJointSites P k (TC.Dat k)).Nsym false (a + 1) sites x y =
        if (eqv x).1 = (eqv y).1 then
          (envJointSites Q k (TC.Dat k)).Nsym false (a + 1) sites' (eqv x).2 (eqv y).2
        else 0 := by
    intro x y
    let emb : Fin L' ↪ Fin P.L :=
      ⟨fun i => Fin.cast hL.symm (j.succAbove i), fun i₁ i₂ h =>
        Fin.succAbove_right_injective (by ext; simpa using congrArg Fin.val h)⟩
    have hs_eq : sites'.map emb = sites := by
      ext s; simp only [Finset.mem_map, sites', Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hs
        have hne : Fin.cast hL s ≠ j := fun he =>
          hsj (by rwa [show Fin.cast hL.symm j = s by ext; simpa using congrArg Fin.val he.symm])
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
        have heq : Fin.cast hL.symm (j.succAbove i) = s := by ext; simpa using congrArg Fin.val hi
        exact ⟨i, heq.symm ▸ hs, heq⟩
    have hT_eq : ∀ T' ∈ sites'.powersetCard (a + 1),
        (envJointSites P k (TC.Dat k)).symProjAt false (T'.map emb) x y =
          if (eqv x).1 = (eqv y).1 then
            (envJointSites Q k (TC.Dat k)).symProjAt false T' (eqv x).2 (eqv y).2
          else 0 := by
      intro T' _
      have hcard : (T'.map emb).card = T'.card := Finset.card_map emb
      by_cases hxy : (eqv x).1 = (eqv y).1
      · rw [if_pos hxy]
        rw [SiteFamily.symProjAt_eq_sum, SiteFamily.symProjAt_eq_sum, hcard,
          Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        congr 1
        let eT : T' ≃ T'.map emb :=
          { toFun := fun i => ⟨emb i.1, Finset.mem_map_of_mem emb i.2⟩
            invFun := fun s => ⟨Classical.choose (Finset.mem_map.mp s.2),
              (Classical.choose_spec (Finset.mem_map.mp s.2)).1⟩
            left_inv := fun i => Subtype.ext (emb.injective
              (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem emb i.2))).2)
            right_inv := fun s => Subtype.ext
              (Classical.choose_spec (Finset.mem_map.mp s.2)).2 }
        have hget_emb : ∀ (e : LowEnv P k (TC.Dat k)) (i : T'),
            ((envJointSites P k (TC.Dat k)).lens (emb i.1)).get e =
              ((envJointSites Q k (TC.Dat k)).lens i.1).get (eqv e).2 := by
          intro e i
          have hpat_i : P.pattern (emb i.1) = Q.pattern i.1 := rfl
          show (e (emb i.1)).bind (slotTagLens P tagPJointLens (emb i.1)).get =
            (e (emb i.1)).bind (slotTagLens Q tagPJointLens i.1).get
          simp [slotTagLens, hpat_i]
        have hset_write_eq : ∀ (g : T' → TC.Dat k × TC.Dat k) (e : LowEnv P k (TC.Dat k)),
            (envJointSites P k (TC.Dat k)).writeOn (T'.map emb) (fun s => g (eT.symm s)) e =
              eqv.symm ((eqv e).1, (envJointSites Q k (TC.Dat k)).writeOn T' g (eqv e).2) := by
          intro g e
          have hfold : ∀ (l : List T') (z : LowEnv P k (TC.Dat k)),
              (eqv (l.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) z)).2 =
                l.foldr (fun i w => ((envJointSites Q k (TC.Dat k)).lens i.1).set w (g i)) (eqv z).2 ∧
              (eqv (l.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) z)).1 =
                (eqv z).1 := by
            intro l z; induction l with
            | nil => exact ⟨rfl, rfl⟩
            | cons i tl ih =>
              simp only [List.foldr_cons]
              have hpat_i : P.pattern (emb i.1) = Q.pattern i.1 := rfl
              constructor
              · funext i'
                by_cases hii : i' = i.1
                · subst hii
                  have hL' : ∀ w, (eqv (((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i))).2 i.1 =
                      (slotTagLens P tagPJointLens (emb i.1)).option.set (w (emb i.1)) (g i) :=
                    fun w => by
                      change Function.update w (emb i.1)
                        ((slotTagLens P tagPJointLens (emb i.1)).option.set (w (emb i.1)) (g i)) (emb i.1) = _
                      rw [Function.update_self]
                  have hR' : ∀ w', (((envJointSites Q k (TC.Dat k)).lens i.1).set w' (g i)) i.1 =
                      (slotTagLens Q tagPJointLens i.1).option.set (w' i.1) (g i) :=
                    fun w' => by
                      change Function.update w' i.1
                        ((slotTagLens Q tagPJointLens i.1).option.set (w' i.1) (g i)) i.1 = _
                      rw [Function.update_self]
                  have hih1 : (List.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) z tl) (emb i.1) =
                      (List.foldr (fun i w => ((envJointSites Q k (TC.Dat k)).lens i.1).set w (g i)) (eqv z).2 tl) i.1 :=
                    congrFun ih.1 i.1
                  rw [hL', hR', hih1]
                  congr 2
                · have hne : emb i' ≠ emb i.1 := fun h => hii (emb.injective h)
                  have hih' := congrFun ih.1 i'
                  change Function.update (List.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) z tl)
                      (emb i.1) _ (emb i') =
                    Function.update (List.foldr (fun i w => ((envJointSites Q k (TC.Dat k)).lens i.1).set w (g i)) (eqv z).2 tl)
                      i.1 _ i'
                  rw [Function.update_of_ne hne, Function.update_of_ne hii]
                  exact hih'
              · have hne : Fin.cast hL.symm j ≠ emb i.1 := fun h =>
                  Fin.succAbove_ne j i.1 (by ext; simpa [emb] using congrArg Fin.val h.symm)
                change Function.update (List.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) z tl)
                    (emb i.1) _ (Fin.cast hL.symm j) = (eqv z).1
                rw [Function.update_of_ne hne]; exact ih.2
          have hperm : ((T'.map emb).attach.toList.map fun s : T'.map emb => (s.1, g (eT.symm s))).Perm
              (T'.attach.toList.map fun i : T' => (emb i.1, g i)) := by
            refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ ?_
            · exact ((Finset.nodup_toList _).map fun a b h => Subtype.ext (by
                have := congrArg Prod.fst h; simpa using this))
            · exact ((Finset.nodup_toList _).map fun a b h => Subtype.ext (emb.injective (by
                have := congrArg Prod.fst h; simpa using this)))
            · ext ⟨s, v⟩
              simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
              constructor
              · rintro ⟨a, ha⟩
                obtain ⟨h1, h2⟩ := Prod.mk.inj ha
                refine ⟨eT.symm a, Prod.ext ?_ h2⟩
                simpa [eT] using (show emb (eT.symm a).1 = a.1 from
                  congrArg Subtype.val (eT.apply_symm_apply a)).trans h1
              · rintro ⟨i, hi⟩
                obtain ⟨h1, h2⟩ := Prod.mk.inj hi
                refine ⟨eT i, Prod.ext (by simpa [eT] using h1) ?_⟩
                simpa [Equiv.symm_apply_apply] using h2
          have hnd_L : (((T'.map emb).attach.toList.map fun s : T'.map emb =>
              (s.1, g (eT.symm s))).map Prod.fst).Nodup := by
            rw [List.map_map]; exact (Finset.nodup_toList _).map Subtype.val_injective
          have hfold_comm : ∀ (l₁ l₂ : List (Fin P.L × (TC.Dat k × TC.Dat k))),
              l₁.Perm l₂ → (l₁.map Prod.fst).Nodup →
              l₁.foldr (fun p w => ((envJointSites P k (TC.Dat k)).lens p.1).set w p.2) e =
                l₂.foldr (fun p w => ((envJointSites P k (TC.Dat k)).lens p.1).set w p.2) e := by
            intro l₁ l₂ hp hnd
            induction hp generalizing e with
            | nil => rfl
            | cons p _ ih =>
              simp only [List.map_cons, List.nodup_cons] at hnd
              simp only [List.foldr_cons, ih e hnd.2]
            | swap q p t =>
              simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              simp only [List.foldr_cons]
              exact ((envJointSites P k (TC.Dat k)).indep p.1 q.1 hnd.1.1).set_comm _ p.2 q.2
            | trans hp₁ _ ih₁ ih₂ =>
              exact (ih₁ e hnd).trans (ih₂ e ((hp₁.map Prod.fst).nodup_iff.mp hnd))
          have hL_eq : (envJointSites P k (TC.Dat k)).writeOn (T'.map emb) (fun s => g (eT.symm s)) e =
              T'.attach.toList.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) e := by
            rw [SiteFamily.writeOn,
              show T'.attach.toList.foldr (fun i w => ((envJointSites P k (TC.Dat k)).lens (emb i.1)).set w (g i)) e =
                (T'.attach.toList.map fun i : T' => (emb i.1, g i)).foldr
                  (fun p w => ((envJointSites P k (TC.Dat k)).lens p.1).set w p.2) e by simp [List.foldr_map],
              show (T'.map emb).attach.toList.foldr
                  (fun s w => ((envJointSites P k (TC.Dat k)).lens s.1).set w (g (eT.symm s))) e =
                ((T'.map emb).attach.toList.map fun s : T'.map emb => (s.1, g (eT.symm s))).foldr
                  (fun p w => ((envJointSites P k (TC.Dat k)).lens p.1).set w p.2) e by simp [List.foldr_map]]
            exact hfold_comm _ _ hperm hnd_L
          apply eqv.injective
          rw [Equiv.apply_symm_apply, hL_eq]
          exact Prod.ext (hfold T'.attach.toList e).2 (hfold T'.attach.toList e).1
        have hlink : ((envJointSites P k (TC.Dat k)).lensOn (T'.map emb)).link x y =
            Option.map (fun p => (fun s => p.1 (eT.symm s), fun s => p.2 (eT.symm s)))
              (((envJointSites Q k (TC.Dat k)).lensOn T').link (eqv x).2 (eqv y).2) := by
          have hget_iff : (∀ s : T'.map emb, (((envJointSites P k (TC.Dat k)).lens s.1).get x).isSome) ↔
              (∀ i : T', (((envJointSites Q k (TC.Dat k)).lens i.1).get (eqv x).2).isSome) :=
            ⟨fun h i => by rw [← hget_emb]; exact h (eT i),
             fun h s => by
               have hs' := h (eT.symm s)
               have hge := hget_emb x (eT.symm s)
               have hmem : emb (eT.symm s).1 = s.1 := congrArg Subtype.val (eT.apply_symm_apply s)
               rw [hmem] at hge
               rw [hge]; exact hs'⟩
          cases hlinkQ : ((envJointSites Q k (TC.Dat k)).lensOn T').link (eqv x).2 (eqv y).2 with
          | none =>
            simp only [Option.map_none]
            by_contra hn
            obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
            have ⟨hgx, hset⟩ := (TC.Lens.link_eq_some_iff
              ((envJointSites P k (TC.Dat k)).lensOn_lawful (T'.map emb))).mp hp
            have hsomeP : ∀ s : T'.map emb, (((envJointSites P k (TC.Dat k)).lens s.1).get x).isSome := by
              by_contra hc; dsimp only [SiteFamily.lensOn] at hgx; split_ifs at hgx
            have hsomeQ : ∀ i : T', (((envJointSites Q k (TC.Dat k)).lens i.1).get (eqv x).2).isSome :=
              hget_iff.mp hsomeP
            have hgetQ : ((envJointSites Q k (TC.Dat k)).lensOn T').get (eqv x).2 =
                some (fun i => p.1 (eT i)) := by
              dsimp only [SiteFamily.lensOn] at hgx ⊢
              split_ifs at hgx ⊢ <;> first | exact absurd hsomeP ‹_› | exact absurd hsomeQ ‹_› | skip
              congr 1; funext i
              have := congrFun (Option.some.inj hgx) (eT i)
              rw [← this]; simp [eT, hget_emb]
            have hsetQ : ((envJointSites Q k (TC.Dat k)).lensOn T').set (eqv x).2 (fun i => p.2 (eT i)) =
                (eqv y).2 := by
              dsimp only [SiteFamily.lensOn] at hset ⊢
              split_ifs at hset ⊢ <;> try contradiction
              have h1 := hset_write_eq (fun i => p.2 (eT i)) x
              have hp2 : (fun s : T'.map emb => p.2 (eT (eT.symm s))) = p.2 := by funext s; simp
              rw [hp2, hset] at h1
              have := congrArg (fun z => (eqv z).2) h1
              simpa [Equiv.apply_symm_apply] using this.symm
            have hsome := (TC.Lens.link_eq_some_iff ((envJointSites Q k (TC.Dat k)).lensOn_lawful T')).mpr
              ⟨hgetQ, hsetQ⟩
            rw [hsome] at hlinkQ; cases hlinkQ
          | some p =>
            simp only [Option.map_some]
            have ⟨hgx, hset⟩ := (TC.Lens.link_eq_some_iff
              ((envJointSites Q k (TC.Dat k)).lensOn_lawful T')).mp hlinkQ
            have hsomeQ : ∀ i : T', (((envJointSites Q k (TC.Dat k)).lens i.1).get (eqv x).2).isSome := by
              by_contra hc; dsimp only [SiteFamily.lensOn] at hgx; split_ifs at hgx with h
              · exact hc h
            have hsomeP : ∀ s : T'.map emb, (((envJointSites P k (TC.Dat k)).lens s.1).get x).isSome :=
              hget_iff.mpr hsomeQ
            have hgetP : ((envJointSites P k (TC.Dat k)).lensOn (T'.map emb)).get x =
                some (fun s => p.1 (eT.symm s)) := by
              dsimp only [SiteFamily.lensOn] at hgx ⊢
              split_ifs at hgx ⊢ <;> try contradiction
              congr 1; funext s
              have := congrFun (Option.some.inj hgx) (eT.symm s)
              rw [← this]
              have hge := hget_emb x (eT.symm s)
              have hm : emb (eT.symm s).1 = s.1 := congrArg Subtype.val (eT.apply_symm_apply s)
              rw [hm] at hge
              exact Option.some.inj ((Option.some_get _).trans (hge.trans (Option.some_get _).symm))
            have hsetP : ((envJointSites P k (TC.Dat k)).lensOn (T'.map emb)).set x (fun s => p.2 (eT.symm s)) = y := by
              dsimp only [SiteFamily.lensOn] at hset ⊢
              split_ifs at hset ⊢ <;> try contradiction
              rw [hset_write_eq, hset, hxy, Prod.eta, Equiv.symm_apply_apply]
            exact (TC.Lens.link_eq_some_iff
              ((envJointSites P k (TC.Dat k)).lensOn_lawful (T'.map emb))).mpr ⟨hgetP, hsetP⟩
        rw [Matrix.sum_apply, Matrix.sum_apply]
        refine (Fintype.sum_equiv (Equiv.permCongr eT) _ _ fun σ => ?_).symm
        simp only [SiteFamily.twist_false, one_smul, SiteFamily.permAt, TC.Lens.op_apply, hlink]
        cases ((envJointSites Q k (TC.Dat k)).lensOn T').link (eqv x).2 (eqv y).2 with
        | none => rfl
        | some p =>
          simp only [Option.map_some, SiteFamily.wordMat_apply]
          refine if_congr ?_ rfl rfl
          constructor
          · intro h; funext s
            have := congrFun h (eT.symm s)
            simpa [Equiv.permCongr_apply] using this
          · intro h; funext i
            have := congrFun h (eT i)
            simpa [Equiv.permCongr_apply, Equiv.symm_apply_apply] using this
      · rw [if_neg hxy]
        simp only [SiteFamily.symProjAt_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        suffices h0 : ∀ σ : Equiv.Perm (T'.map emb),
            (envJointSites P k (TC.Dat k)).permAt (T'.map emb) σ x y = 0 by simp [h0]
        intro σ; simp only [SiteFamily.permAt, TC.Lens.op_apply]
        have hl : ((envJointSites P k (TC.Dat k)).lensOn (T'.map emb)).link x y = none := by
          by_contra hn
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
          have ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
            ((envJointSites P k (TC.Dat k)).lensOn_lawful (T'.map emb))).mp hp
          have hnot : Fin.cast hL.symm j ∉ T'.map emb := fun hm => by
            obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
            exact Fin.succAbove_ne j i (by ext; simpa using congrArg Fin.val hi)
          have hfix : ∀ (l : List (T'.map emb)),
              l.foldr (fun q e' => ((envJointSites P k (TC.Dat k)).lens q.1).set e' (p.2 q)) x
                (Fin.cast hL.symm j) = x (Fin.cast hL.symm j) := fun l => by
            induction l with
            | nil => rfl
            | cons q tl ih =>
              simp only [List.foldr_cons]
              have hne : Fin.cast hL.symm j ≠ q.1 := fun he => hnot (he ▸ q.2)
              change Function.update (tl.foldr (fun q e' => ((envJointSites P k (TC.Dat k)).lens q.1).set e' (p.2 q)) x)
                q.1 _ (Fin.cast hL.symm j) = x (Fin.cast hL.symm j)
              rw [Function.update_of_ne hne]; exact ih
          apply hxy; show x (Fin.cast hL.symm j) = y (Fin.cast hL.symm j)
          rw [← hset]
          simp only [SiteFamily.lensOn]
          split_ifs
          · exact (hfix _).symm
          · rfl
        rw [hl]; rfl
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def, Matrix.sum_apply, Matrix.sum_apply]
    have hpow : sites.powersetCard (a + 1) = (sites'.powersetCard (a + 1)).map
        ⟨fun T' => T'.map emb, Finset.map_injective emb⟩ := by
      rw [← hs_eq]
      ext T; simp only [Finset.mem_powersetCard, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨sites'.filter fun i => emb i ∈ T, ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
        · rw [← Finset.card_map emb]
          have : (sites'.filter fun i => emb i ∈ T).map emb = T := by
            ext s; simp only [Finset.mem_map, Finset.mem_filter]
            constructor
            · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
            · intro hs; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hsub hs)
              exact ⟨i, ⟨hi, hs⟩, rfl⟩
          rwa [this]
        · ext s; simp only [Finset.mem_map, Finset.mem_filter]
          constructor
          · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
          · intro hs; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hsub hs)
            exact ⟨i, ⟨hi, hs⟩, rfl⟩
      · rintro ⟨T', ⟨hsub, hcard⟩, rfl⟩
        exact ⟨Finset.map_subset_map.mpr hsub, by rwa [Finset.card_map]⟩
    rw [hpow, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    by_cases hxy : (eqv x).1 = (eqv y).1
    · rw [if_pos hxy]
      exact Finset.sum_congr rfl fun T' hT' => by rw [hT_eq T' hT', if_pos hxy]
    · rw [if_neg hxy]
      exact Finset.sum_eq_zero fun T' hT' => by rw [hT_eq T' hT', if_neg hxy]
  have h := nullProj_block_diag eqv
    ((envJointSites P k (TC.Dat k)).Nsym false (a + 1) sites)
    ((envJointSites Q k (TC.Dat k)).Nsym false (a + 1) sites')
    ((envJointSites P k (TC.Dat k)).Nsym_isHermitian _ _ _)
    ((envJointSites Q k (TC.Dat k)).Nsym_isHermitian _ _ _) hN_block e₁ e₂
  have h12' : (eqv e₁).1 = (eqv e₂).1 := h12
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, h, if_pos h12']; rfl

private theorem finalExp_erase_idle_le {D k : ℕ} [NeZero D] {cs : TC.LowConsts}
    (LP : TC.LowParams cs k) (S : TC.Sectors k D) (θ : LC.Theta1 k (TC.Dat k)) :
    ∀ (m : ℕ) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
      (act sites : Finset (Fin P.L)) (ℓ : ℕ),
      act ⊆ slotSet P true → sites ⊆ act → (slotSet P true \ act).card = m →
      sites.card ≤ ℓ → ℓ ≤ 2 * (2 ^ k) ^ 3 →
      finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
        (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
        (((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv P k (TC.Dat k) true act) *
          (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
            (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites)) ≤
        LP.r ^ act.card * (1 - LP.r) ^ m * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  intro m
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hVA := LC.boxA1_iso S hpA hηA θ
  have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
  have hVB1 := LC.boxB1_iso S hpB hηB ⟨zero_le_one, le_rfl⟩ θ
  induction m with
  | zero =>
    intro P act sites ℓ hact hsites hcard hℓ hℓn
    have heq_act : act = slotSet P true :=
      Finset.Subset.antisymm hact (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    subst heq_act
    set G := (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites
    set QA := outActProjEnv P k (TC.Dat k) true (slotSet P true)
    have hcomm : Commute QA (1 - G) :=
      (Commute.one_right _).sub_right
        ((envJointSites_sectorProj_commute_outAct P sites _ true (slotSet P true)).symm)
    have hpres : ∀ e₁ e₂ : LowEnv P k (TC.Dat k),
        G e₁ e₂ ≠ 0 → outActiveSet P true e₁ = outActiveSet P true e₂ := by
      intro e₁ e₂ h0
      by_contra hne
      have hc := envJointSites_sectorProj_commute_outAct (k := k) (κ := TC.Dat k) P sites
        (jointRow (2 ^ k) ℓ) true (outActiveSet P true e₁)
      have := congrFun (congrFun hc.eq e₁) e₂
      simp [outActProjEnv, Matrix.mul_diagonal, Matrix.diagonal_mul, hne] at this
      exact h0 (this (Ne.symm hne)).symm
    have h1 := final_allActive_eq_scale P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r θ
      (LC.basisInput S true)
    set v := LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
    set v1 := LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) 1 θ).iso (LC.basisInput S true)
    have hstep1 : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
          (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
        (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) =
        LP.r ^ (slotSet P true).card *
          finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) 1 θ).iso (LC.basisInput S true)
            (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) := by
      have hvec : LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) *ᵥ v =
          ((Real.sqrt LP.r : ℂ) ^ (slotSet P true).card) •
            (LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) *ᵥ v1) := by
        have hvQ : LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) *ᵥ v =
            ((Real.sqrt LP.r : ℂ) ^ (slotSet P true).card) •
              (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) *ᵥ v1) := by
          funext ⟨o, ref, e⟩
          have hd : ∀ x : LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) → ℂ,
              (LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) *ᵥ x) (o, ref, e) =
                if outActiveSet P true e = slotSet P true then x (o, ref, e) else 0 := by
            intro x; simp only [LC.lift, QA, outActProjEnv, Matrix.mulVec, dotProduct,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
              · rw [Finset.sum_eq_single e]
                · by_cases hact_e : outActiveSet P true e = slotSet P true <;> simp [hact_e]
                · intro e' _ he'; simp [Ne.symm he']
                · intro hm; exact absurd (Finset.mem_univ e) hm
              · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
              · intro hm; exact absurd (Finset.mem_univ ref) hm
            · intro o' _ ho'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ho']
            · intro hm; exact absurd (Finset.mem_univ o) hm
          rw [hd v, Pi.smul_apply, smul_eq_mul, hd v1]
          split_ifs with ho
          · exact h1 o ref e ho
          · simp
        have hlc : LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) =
            LC.lift P (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) * LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) := by
          have : ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) =
              (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) * ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) := by
            rw [show (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
              (1 : CMatrix (LC.Ref k)) ⊗ₖ (1 - G) from LAppRetainedAux.one_sub_kron_one G]
            simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hcomm.eq]
          rw [this, LC.lift_mul]
        rw [hlc, ← Matrix.mulVec_mulVec, hvQ, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      simp only [finalExp]
      have hsq : ∀ (w : LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) → ℂ)
          (X : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)))),
          X.IsHermitian → X * X = X →
          (star w ⬝ᵥ (X *ᵥ w)).re = ∑ q, ‖(X *ᵥ w) q‖ ^ 2 := fun w X hXh hXp => by
        have hXX : X = Xᴴ * X := by rw [hXh.eq, hXp]
        conv_lhs => rw [hXX]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun q _ => by
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
      have hM_h : (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)).IsHermitian := by
        rw [LAppRetainedAux.one_sub_kron_one G,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.IsHermitian,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul,
          (Matrix.isHermitian_one.sub ((envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _)).eq,
          (by dsimp only [QA]; rw [outActProjEnv, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp : QA.IsHermitian).eq,
          hcomm.symm.eq]
      have hM_p : (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) *
          (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) =
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) := by
        rw [LAppRetainedAux.one_sub_kron_one G]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        congr 1
        have hQp : QA * QA = QA := by
          dsimp only [QA]; rw [outActProjEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext _; split_ifs <;> simp
        have hGp : (1 - G) * (1 - G) = 1 - G := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            (envJointSites P k (TC.Dat k)).sectorProj_mul_self, Matrix.one_mul, sub_self, sub_zero]
        calc QA * (1 - G) * (QA * (1 - G)) = QA * ((1 - G) * QA) * (1 - G) := by simp only [Matrix.mul_assoc]
          _ = QA * (QA * (1 - G)) * (1 - G) := by rw [hcomm.symm.eq]
          _ = (QA * QA) * ((1 - G) * (1 - G)) := by simp only [Matrix.mul_assoc]
          _ = QA * (1 - G) := by rw [hQp, hGp]
      have hLM_h : (LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G))).IsHermitian := by
        rw [LC.lift, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hM_h.eq]
      have hLM_p : LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) *
          LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) =
          LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G)) := by
        rw [← LC.lift_mul, hM_p]
      rw [hsq v _ hLM_h hLM_p, hsq v1 _ hLM_h hLM_p, hvec]
      simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
        Real.sq_sqrt LP.r_pos.le, ← Finset.mul_sum]
    rw [hstep1, pow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg LP.r_pos.le _)
    have hle1 : ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤
        1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G := by
      rw [LAppRetainedAux.one_sub_kron_one G,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.le_iff, ← LAppRetainedAux.kronecker_sub_r]
      refine Matrix.PosSemidef.kronecker Matrix.PosSemidef.one ?_
      have heq : (1 - G) - QA * (1 - G) = (1 - QA) * (1 - G) := by
        simp only [Matrix.sub_mul, Matrix.one_mul]
      rw [heq]
      have hQp : (1 - QA) * (1 - QA) = 1 - QA := by
        have hqq : QA * QA = QA := by
          dsimp only [QA]; rw [outActProjEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext _; split_ifs <;> simp
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hqq,
          Matrix.one_mul, sub_self, sub_zero]
      have hQh : (1 - QA).IsHermitian :=
        Matrix.isHermitian_one.sub (by dsimp only [QA]; rw [outActProjEnv, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp)
      have hGp : (1 - G) * (1 - G) = 1 - G := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
          (envJointSites P k (TC.Dat k)).sectorProj_mul_self, Matrix.one_mul, sub_self, sub_zero]
      have hGh : (1 - G).IsHermitian :=
        Matrix.isHermitian_one.sub ((envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _)
      have hc : Commute (1 - QA) (1 - G) := (Commute.one_left _).sub_left hcomm
      exact TC.posSemidef_of_isProj
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hGh.eq, hQh.eq, hc.symm.eq])
        (by calc (1 - QA) * (1 - G) * ((1 - QA) * (1 - G))
              = (1 - QA) * ((1 - G) * (1 - QA)) * (1 - G) := by simp only [Matrix.mul_assoc]
            _ = (1 - QA) * ((1 - QA) * (1 - G)) * (1 - G) := by rw [hc.symm.eq]
            _ = ((1 - QA) * (1 - QA)) * ((1 - G) * (1 - G)) := by simp only [Matrix.mul_assoc]
            _ = (1 - QA) * (1 - G) := by rw [hQp, hGp])
    refine (finalExp_mono P _ _ (LC.basisInput S true) hle1).trans ?_
    let g : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) (TC.Dat k × TC.Dat k) :=
      slotTagLens P tagPJointLens
    have hg : ∀ s, (g s).Lawful := fun s => slotTagLens_lawful P tagPJointLens_lawful s
    have hW : Fintype.card (TC.Dat k × TC.Dat k) = (2 ^ k) ^ 2 := by
      simp [TC.Dat, sq, ← pow_add]
    have heff : ∀ s ∈ sites,
        EffectLE (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
          (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) 1 θ).iso) s) (g s)
          (1 / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
      have hpat : P.pattern s = true := mem_slotSet.mp (hact (hsites hs))
      rw [show g s = TC.Lens.empty.sum tagPJointLens by simp [g, slotTagLens, hpat]]
      refine EffectLE.slot_of_true hpat ?_
      simpa [LC.boxB1, Nat.cast_pow] using
        box1_tagPJoint_effectLE S (LP.p LP.c) hηB zero_le_one θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
    have htail := joint_row_tail_weighted P _ _ hVA hVB1 g hg hW zero_le_one sites heff
      (by rw [mul_one]; exact_mod_cast hℓ) hℓn (LC.basisInput S true)
    rw [LC.basisInput_norm S true, mul_one] at htail
    have hge : 32 * 2 ^ k ≤ jointRow (2 ^ k) ℓ := by
      have hj := le_jointRow (2 ^ k) ℓ
      rw [Cj_eq, Nat.cast_ofNat] at hj
      have : (32 : ℝ) * (2 ^ k : ℕ) ≤ (jointRow (2 ^ k) ℓ : ℝ) := by
        linarith [Real.sqrt_nonneg (((2 ^ k : ℕ) : ℝ) * ℓ)]
      exact_mod_cast this
    have htail' : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
        (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) 1 θ).iso (LC.basisInput S true)
        (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤ (1 / 2 : ℝ) ^ (jointRow (2 ^ k) ℓ + 1) := by
      simpa [G, g, slotFamily_joint_sectorProj_eq, one_div, inv_pow] using htail
    exact htail'.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hge 1))
  | succ m ih =>
    intro P act sites ℓ hact hsites hcard hℓ hℓn
    have hne : (slotSet P true \ act).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_pat : P.pattern j₀ = true := mem_slotSet.mp (Finset.mem_sdiff.mp hj₀).1
    have hj₀_not : j₀ ∉ act := (Finset.mem_sdiff.mp hj₀).2
    have hL_pos : 0 < P.L := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
    set L' : ℕ := P.L - 1
    have hL : P.L = L' + 1 := by omega
    set j : Fin (L' + 1) := Fin.cast hL j₀
    have hj_eq : Fin.cast hL.symm j = j₀ := by ext; simp [j]
    set Q := eraseSlot P L' hL j
    let emb : Fin L' ↪ Fin P.L :=
      ⟨fun i => Fin.cast hL.symm (j.succAbove i), fun i₁ i₂ h =>
        Fin.succAbove_right_injective (by ext; simpa using congrArg Fin.val h)⟩
    let act' : Finset (Fin L') := Finset.univ.filter fun i => emb i ∈ act
    let sites' : Finset (Fin L') := Finset.univ.filter fun i => emb i ∈ sites
    have hact_map : act'.map emb = act := by
      ext s; simp only [Finset.mem_map, act', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hs
        have hne' : Fin.cast hL s ≠ j := fun he =>
          hj₀_not (by rwa [show j₀ = s by rw [← hj_eq]; ext; simpa using congrArg Fin.val he.symm])
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne'
        have heq : emb i = s := by ext; simpa [emb] using congrArg Fin.val hi
        exact ⟨i, heq.symm ▸ hs, heq⟩
    have hsites_map : sites'.map emb = sites := by
      ext s; simp only [Finset.mem_map, sites', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hs
        have hne' : Fin.cast hL s ≠ j := fun he =>
          hj₀_not (hsites (by rwa [show j₀ = s by rw [← hj_eq]; ext; simpa using congrArg Fin.val he.symm]))
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne'
        have heq : emb i = s := by ext; simpa [emb] using congrArg Fin.val hi
        exact ⟨i, heq.symm ▸ hs, heq⟩
    have hact' : act' ⊆ slotSet Q true := fun i hi => by
      have hm : emb i ∈ act := (Finset.mem_filter.mp hi).2
      have hp : P.pattern (emb i) = true := mem_slotSet.mp (hact hm)
      exact mem_slotSet.mpr hp
    have hsites' : sites' ⊆ act' := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsites (Finset.mem_filter.mp hi).2⟩
    have hcard_act : act'.card = act.card := by rw [← hact_map, Finset.card_map]
    have hcard_sites : sites'.card = sites.card := by rw [← hsites_map, Finset.card_map]
    have hcard_diff : (slotSet Q true \ act').card = m := by
      have hmap : (slotSet Q true \ act').map emb = (slotSet P true \ act).erase j₀ := by
        ext s
        rw [Finset.mem_map, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨i, hi, hieq⟩
          obtain ⟨hiQ, hiA⟩ := Finset.mem_sdiff.mp hi
          refine ⟨fun he => Fin.succAbove_ne j i (by
            have := hieq.trans he
            rw [← hj_eq] at this; ext; simpa [emb] using congrArg Fin.val this), ?_, ?_⟩
          · rw [← hieq]; exact mem_slotSet.mpr (by
              have h := mem_slotSet.mp hiQ; exact h)
          · intro hmem; apply hiA; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hieq]⟩
        · rintro ⟨hne', hsP, hsA⟩
          have hc : Fin.cast hL s ≠ j := fun he =>
            hne' (by rw [← hj_eq]; ext; simpa using congrArg Fin.val he)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hc
          have heq : emb i = s := by ext; simpa [emb] using congrArg Fin.val hi
          refine ⟨i, Finset.mem_sdiff.mpr ⟨mem_slotSet.mpr (by
            have h : P.pattern (emb i) = true := mem_slotSet.mp (heq.symm ▸ hsP); exact h), ?_⟩, heq⟩
          intro hmem; apply hsA; have := (Finset.mem_filter.mp hmem).2; rwa [heq] at this
      have h1 : (slotSet Q true \ act').card = ((slotSet P true \ act).erase j₀).card := by
        rw [← hmap, Finset.card_map]; rfl
      rw [h1, Finset.card_erase_of_mem hj₀, hcard]; omega
    have hred : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
          (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
          (((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv P k (TC.Dat k) true act) *
            (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
              (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites)) =
        (1 - LP.r) *
          finalExp Q (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
            (((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv Q k (TC.Dat k) true act') *
              (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
                (envJointSites Q k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites')) := by
      set v := LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
        (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
      set v' := LC.final Q (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
        (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S true)
      set GP := (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites
      set GQ := (envJointSites Q k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) sites'
      have hrm_act : ∀ e : LowEnv P k (TC.Dat k), e j₀ = some (Sum.inr .idle) →
          (outActiveSet P true e = act ↔ outActiveSet Q true (fun i => e (emb i)) = act') := by
        intro e hej
        constructor
        · intro heq; ext i
          have hmem : emb i ∈ outActiveSet P true e ↔ emb i ∈ act := by rw [heq]
          have hact' : i ∈ act' ↔ emb i ∈ act :=
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ (i : Fin L')))
          refine Iff.trans ?_ hact'.symm
          rw [← hmem]
          simp only [outActiveSet, Finset.mem_filter, mem_slotSet]
          have hpat_i : Q.pattern i = P.pattern (emb i) := rfl
          have htag_i : ((e (emb i)).bind (slotTagLens Q (activeTagLens k (TC.Dat k)) i).get).isSome =
              ((e (emb i)).bind (slotTagLens P (activeTagLens k (TC.Dat k)) (emb i)).get).isSome := by
            simp only [slotTagLens, hpat_i]
          rw [hpat_i, htag_i]
        · intro heq; ext s
          by_cases hsj : s = j₀
          · subst hsj; constructor
            · intro hm; exfalso
              have := (Finset.mem_filter.mp hm).2
              simp [hej, slotTagLens, hj₀_pat, TC.Lens.sum, activeTagLens] at this
            · intro hm; exact absurd hm hj₀_not
          · have hne' : Fin.cast hL s ≠ j := fun he =>
              hsj (by rw [← hj_eq]; ext; simpa using congrArg Fin.val he)
            obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne'
            have hs_eq : emb i = s := by ext; simpa [emb] using congrArg Fin.val hi
            have hmem : i ∈ outActiveSet Q true (fun i => e (emb i)) ↔ i ∈ act' :=
              Iff.of_eq (congrArg (i ∈ ·) heq)
            rw [← hs_eq]
            have hact' : i ∈ act' ↔ emb i ∈ act :=
              Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
            rw [← hact', ← hmem]
            simp only [outActiveSet, Finset.mem_filter, mem_slotSet]
            have hpat_i : Q.pattern i = P.pattern (emb i) := rfl
            have htag_i : ((e (emb i)).bind (slotTagLens Q (activeTagLens k (TC.Dat k)) i).get).isSome =
                ((e (emb i)).bind (slotTagLens P (activeTagLens k (TC.Dat k)) (emb i)).get).isSome := by
              simp only [slotTagLens, hpat_i]
            rw [← hpat_i, ← htag_i]
            exact ⟨fun ⟨hp, ht⟩ => Finset.mem_filter.mpr ⟨(mem_slotSet (P := Q)).mpr hp, ht⟩,
              fun hm => let ⟨hp, ht⟩ := Finset.mem_filter.mp hm; ⟨(mem_slotSet (P := Q)).mp hp, ht⟩⟩
      have hv_idle : ∀ (o : (Fin 2 × Fin D) × P.Junk) (ref : LC.Ref k) (e : LowEnv P k (TC.Dat k)),
          outActiveSet P true e = act → e j₀ ≠ some (Sum.inr .idle) →
          v (o, ref, e) = 0 := by
        intro o ref e ho hne_idle
        cases he : e j₀ with
        | none => exact LC.final_apply_of_eq_none _ _ _ _ he
        | some x =>
          have hna : j₀ ∉ outActiveSet P true e := ho ▸ hj₀_not
          cases x with
          | inr l =>
            have hl : l = .idle := by
              cases l with
              | idle => rfl
              | _ =>
                exfalso; exact hna (Finset.mem_filter.mpr
                  ⟨(Finset.mem_sdiff.mp hj₀).1, by simp [he, slotTagLens, hj₀_pat, TC.Lens.sum, activeTagLens]⟩)
            exact absurd (he.trans (by rw [hl])) hne_idle
          | inl l =>
            by_cases hn : ∃ s, e s = none
            · obtain ⟨s, hs⟩ := hn; exact LC.final_apply_of_eq_none _ _ _ _ hs
            · push_neg at hn
              let f := fun s => (e s).get (Option.isSome_iff_ne_none.mpr (hn s))
              have hf : e = fun s => some (f s) := by funext s; simp [f]
              have hfj : f j₀ = Sum.inl l := by
                have := congrFun hf j₀; rw [he] at this; exact Option.some.inj this.symm
              dsimp only [v]
              rw [hf, LC.final_apply_some]
              refine Finset.sum_eq_zero fun i _ => ?_
              have hpref0 : ∀ t, j₀.val < t →
                  P.prefixOp (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
                    (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) f t = 0 := by
                intro t ht; induction t with
                | zero => omega
                | succ t iht =>
                  by_cases htl : t < P.L
                  · rw [P.prefixOp_succ _ _ f htl]
                    by_cases htj : t = j₀.val
                    · rw [show (⟨t, htl⟩ : Fin P.L) = j₀ from Fin.ext htj,
                        TC.Protocol.stepOp, TC.Protocol.slotKraus, hj₀_pat, hfj,
                        TC.Protocol.boxKraus_true_inl, Matrix.zero_kronecker, Matrix.mul_zero,
                        Matrix.zero_mul]
                    · rw [iht (by omega), Matrix.mul_zero]
                  · rw [P.prefixOp_succ_of_le _ _ f (not_lt.mp htl)]; exact iht (by omega)
              rw [TC.Protocol.kraus_apply, TC.Protocol.pathOp, hpref0 P.L j₀.isLt,
                Matrix.mul_zero, Matrix.zero_mul]; simp
      have hsq_exp : ∀ (R : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
          (A : Finset (Fin R.L)) (S' : Finset (Fin R.L))
          (w : (Fin 2 × Fin D) × R.Junk → LC.Ref k → LowEnv R k (TC.Dat k) → ℂ),
          let GR := (envJointSites R k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) ℓ) S'
          let QA := outActProjEnv R k (TC.Dat k) true A
          let X := ((1 : CMatrix (LC.Ref k)) ⊗ₖ QA) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ GR)
          (star (fun q => w q.1 q.2.1 q.2.2) ⬝ᵥ (LC.lift R X *ᵥ fun q => w q.1 q.2.1 q.2.2)).re =
            ∑ o, ∑ ref, ∑ e, ‖((1 - GR) *ᵥ fun e' =>
              if outActiveSet R true e' = A then w o ref e' else 0) e‖ ^ 2 := by
        intro R A S' w GR QA X
        have hcomm : Commute QA (1 - GR) :=
          (Commute.one_right _).sub_right
            (envJointSites_sectorProj_commute_outAct R S' _ true A).symm
        have hQh : QA.IsHermitian := by
          dsimp only [QA]; rw [outActProjEnv, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp
        have hQp : QA * QA = QA := by
          dsimp only [QA]; rw [outActProjEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext _; split_ifs <;> simp
        have hGh : (1 - GR).IsHermitian :=
          Matrix.isHermitian_one.sub ((envJointSites R k (TC.Dat k)).sectorProj_isHermitian _ _ _)
        have hGp : (1 - GR) * (1 - GR) = 1 - GR := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            (envJointSites R k (TC.Dat k)).sectorProj_mul_self, Matrix.one_mul, sub_self, sub_zero]
        have hXeq : X = (1 : CMatrix (LC.Ref k)) ⊗ₖ ((1 - GR) * QA) := by
          have : (1 : CMatrix (LC.Ref k × LowEnv R k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ GR =
              (1 : CMatrix (LC.Ref k)) ⊗ₖ (1 - GR) := by
            ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩; by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂ <;>
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hr, he]
          dsimp only [X]
          rw [this, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hcomm.eq]
        have hXh : ((1 - GR) * QA).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQh.eq, hGh.eq, hcomm.eq]
        have hXp : ((1 - GR) * QA) * ((1 - GR) * QA) = (1 - GR) * QA := by
          calc (1 - GR) * QA * ((1 - GR) * QA) = (1 - GR) * (QA * (1 - GR)) * QA := by simp only [Matrix.mul_assoc]
            _ = (1 - GR) * ((1 - GR) * QA) * QA := by rw [hcomm.eq]
            _ = ((1 - GR) * (1 - GR)) * (QA * QA) := by simp only [Matrix.mul_assoc]
            _ = (1 - GR) * QA := by rw [hGp, hQp]
        have hLXh : (LC.lift R X).IsHermitian := by
          rw [LC.lift, hXeq, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            hXh.eq]
        have hLXp : LC.lift R X * LC.lift R X = LC.lift R X := by
          rw [← LC.lift_mul, hXeq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hXp]
        have hq : (star (fun q => w q.1 q.2.1 q.2.2) ⬝ᵥ (LC.lift R X *ᵥ fun q => w q.1 q.2.1 q.2.2)).re =
            ∑ q, ‖(LC.lift R X *ᵥ fun q => w q.1 q.2.1 q.2.2) q‖ ^ 2 := by
          conv_lhs => rw [show LC.lift R X = (LC.lift R X)ᴴ * LC.lift R X by rw [hLXh.eq, hLXp]]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
            star_star, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun q _ => by
            rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
        rw [hq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ref _ => Finset.sum_congr rfl fun e _ => ?_
        congr 2
        simp only [LC.lift, hXeq, Matrix.mulVec, dotProduct,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single ref]
          · simp only [↓reduceIte, one_mul, QA, outActProjEnv, Matrix.mul_diagonal]
            refine Finset.sum_congr rfl fun e' _ => ?_
            split_ifs <;> simp
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · intro hm; exact absurd (Finset.mem_univ ref) hm
        · intro o' _ ho'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ho']
        · intro hm; exact absurd (Finset.mem_univ o) hm
      simp only [finalExp]
      rw [hsq_exp P act sites (fun o ref e => v (o, ref, e)),
        hsq_exp Q act' sites' (fun o ref e => v' (o, ref, e)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ref _ => ?_
      have hterm_eq : ∀ e : LowEnv P k (TC.Dat k),
          ((1 - GP) *ᵥ fun e' => if outActiveSet P true e' = act then v (o, ref, e') else 0) e =
            if e j₀ = some (Sum.inr .idle) then
              (Real.sqrt (1 - LP.r) : ℂ) *
                ((1 - GQ) *ᵥ fun e'' => if outActiveSet Q true e'' = act' then v' (o, ref, e'') else 0)
                  (fun i => e (emb i))
            else 0 := by
        intro e
        have hG_pres : ∀ e₁ e₂ : LowEnv P k (TC.Dat k),
            e₁ j₀ ≠ e₂ j₀ → (1 - GP) e₁ e₂ = 0 := by
          intro e₁ e₂ hne
          have hGP0 : GP e₁ e₂ = 0 := by
            have hne1 : e₁ ≠ e₂ := fun he => hne (he ▸ rfl)
            have hN_pres : ∀ (x y : LowEnv P k (TC.Dat k)),
                (envJointSites P k (TC.Dat k)).Nsym false (jointRow (2 ^ k) ℓ + 1) sites x y ≠ 0 →
                x j₀ = y j₀ := by
              intro x y h0
              by_contra hxy
              apply h0
              rw [SiteFamily.Nsym_def, Matrix.sum_apply]
              refine Finset.sum_eq_zero fun T hT => ?_
              rw [SiteFamily.symProjAt_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
              suffices hs0 : ∀ σ : Equiv.Perm T,
                  (envJointSites P k (TC.Dat k)).permAt T σ x y = 0 by simp [hs0]
              intro σ; simp only [SiteFamily.permAt, TC.Lens.op_apply]
              cases hl : ((envJointSites P k (TC.Dat k)).lensOn T).link x y with
              | none => rfl
              | some p =>
                exfalso; apply hxy
                have ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
                  ((envJointSites P k (TC.Dat k)).lensOn_lawful T)).mp hl
                have hnot : j₀ ∉ T := fun hm => hj₀_not (hsites ((Finset.mem_powersetCard.mp hT).1 hm))
                have hfix : ∀ (l : List T),
                    l.foldr (fun q e' => ((envJointSites P k (TC.Dat k)).lens q.1).set e' (p.2 q)) x j₀ = x j₀ := fun l => by
                  induction l with
                  | nil => rfl
                  | cons q tl ih =>
                    simp only [List.foldr_cons]
                    have hne : j₀ ≠ q.1 := fun he => hnot (he ▸ q.2)
                    change Function.update (tl.foldr (fun q e' => ((envJointSites P k (TC.Dat k)).lens q.1).set e' (p.2 q)) x)
                      q.1 _ j₀ = x j₀
                    rw [Function.update_of_ne hne]; exact ih
                rw [← hset]; simp only [SiteFamily.lensOn]
                split_ifs
                · exact (hfix _).symm
                · rfl
            have hdiag_comm : Commute ((envJointSites P k (TC.Dat k)).Nsym false (jointRow (2 ^ k) ℓ + 1) sites)
                (Matrix.diagonal fun e : LowEnv P k (TC.Dat k) => if e j₀ = e₁ j₀ then (1 : ℂ) else 0) := by
              change _ * Matrix.diagonal _ = Matrix.diagonal _ * _
              ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
              by_cases h0 : (envJointSites P k (TC.Dat k)).Nsym false (jointRow (2 ^ k) ℓ + 1) sites x y = 0
              · simp [h0]
              · rw [hN_pres x y h0, mul_comm]
            have := congrFun (congrFun (nullProj_commute hdiag_comm).eq e₁) e₂
            rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, if_neg hne.symm,
              mul_zero, one_mul] at this
            simpa [GP, SiteFamily.sectorProj_def] using this.symm
          have hne1 : e₁ ≠ e₂ := fun he => hne (he ▸ rfl)
          simp [Matrix.sub_apply, Matrix.one_apply, hne1, hGP0]
        split_ifs with hej
        · rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
          let eqv_sub : {e' : LowEnv P k (TC.Dat k) // e' j₀ = some (Sum.inr LC.Lab1.idle)} ≃
              LowEnv Q k (TC.Dat k) :=
            { toFun := fun e' i => e'.1 (emb i)
              invFun := fun e'' => ⟨fun s => j.insertNth
                (α := fun _ => Option (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)))
                (some (Sum.inr LC.Lab1.idle)) e'' (Fin.cast hL s), by
                rw [← hj_eq]; dsimp only
                rw [show Fin.cast hL (Fin.cast hL.symm j) = j by ext; simp,
                  Fin.insertNth_apply_same]⟩
              left_inv := fun ⟨e', he'⟩ => Subtype.ext <| by
                funext s; by_cases hs : Fin.cast hL s = j
                · dsimp only; rw [hs, Fin.insertNth_apply_same, ← he']; congr 1
                  rw [← hj_eq]; ext; simpa using congrArg Fin.val hs.symm
                · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hs
                  dsimp only; rw [← hi, Fin.insertNth_apply_succAbove]
                  congr 1; ext; simpa [emb] using congrArg Fin.val hi
              right_inv := fun e'' => by
                funext i; dsimp only
                rw [show Fin.cast hL (emb i) = j.succAbove i by ext; simp [emb],
                  Fin.insertNth_apply_succAbove] }
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun e' => e' j₀ = some (Sum.inr .idle)))
            fun e' _ he' => by
              have hne : e j₀ ≠ e' j₀ := fun h => he' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm.trans hej⟩)
              rw [hG_pres e e' hne, zero_mul]]
          have hinv : ∀ (e' : LowEnv P k (TC.Dat k)) (h : e' j₀ = some (Sum.inr LC.Lab1.idle)),
              (eqv_sub.symm (fun i => e' (emb i))).1 = e' :=
            fun e' h => congrArg Subtype.val (eqv_sub.symm_apply_apply ⟨e', h⟩)
          refine Finset.sum_bij (fun e' _ => fun i => e' (emb i))
            (fun _ _ => Finset.mem_univ _)
            (fun e₁ he₁ e₂ he₂ h => by
              have := congrArg (fun x => (eqv_sub.symm x).1) h
              dsimp only at this
              rw [hinv e₁ (Finset.mem_filter.mp he₁).2, hinv e₂ (Finset.mem_filter.mp he₂).2] at this
              exact this)
            (fun e'' _ => ⟨(eqv_sub.symm e'').1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv_sub.symm e'').2⟩,
              eqv_sub.apply_symm_apply e''⟩)
            fun e' he' => ?_
          set e'' : LowEnv Q k (TC.Dat k) := fun i => e' (emb i)
          have he'_eq : (eqv_sub.symm e'').1 = e' := hinv e' (Finset.mem_filter.mp he').2
          have h12 : e (Fin.cast hL.symm j) = e' (Fin.cast hL.symm j) := by
            rw [hj_eq, hej, (Finset.mem_filter.mp he').2]
          have hGP_eq : (1 - GP) e e' = (1 - GQ) (fun i => e (emb i)) e'' := by
            have hsec := sectorProj_eraseSlot P L' hL j sites
              (hj_eq.symm ▸ fun hm => hj₀_not (hsites hm)) (jointRow (2 ^ k) ℓ)
              e e' (hj_eq.symm ▸ hj₀_pat) h12
            have heq_e : (e = e') ↔ ((fun i => e (emb i)) = e'') := by
              constructor
              · exact fun h => congrArg (fun f i => f (emb i)) h
              · intro h; have := congrArg (fun x => (eqv_sub.symm x).1) h
                exact (hinv e hej).symm.trans (this.trans he'_eq)
            simp only [Matrix.sub_apply, Matrix.one_apply,
              show GP e e' = GQ (fun i => e (emb i)) e'' from by simpa [emb, e''] using hsec]
            congr 1; exact if_congr heq_e rfl rfl
          rw [hGP_eq, ← mul_assoc, mul_comm (Real.sqrt (1 - LP.r) : ℂ), mul_assoc]
          congr 1
          have hiff := hrm_act e' (Finset.mem_filter.mp he').2
          by_cases ho : outActiveSet Q true e'' = act'
          · rw [if_pos ho, if_pos (hiff.mpr ho)]
            have hv_eq := final_eraseSlot_idle P L' hL j S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
              (LP.η LP.c) LP.r θ (hj_eq.symm ▸ hj₀_pat) (LC.basisInput S true) o ref
              e' (hj_eq.symm ▸ (Finset.mem_filter.mp he').2)
            simpa [v, v', Q, emb, e''] using hv_eq
          · rw [if_neg ho, if_neg (mt hiff.mp ho), mul_zero]
        · rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun e' _ => ?_
          by_cases h12 : e j₀ = e' j₀
          · have hne' : e' j₀ ≠ some (Sum.inr .idle) := h12 ▸ hej
            split_ifs with ho
            · rw [hv_idle o ref e' ho hne', mul_zero]
            · simp
          · rw [hG_pres e e' h12, zero_mul]
      conv_lhs => arg 2; ext e; rw [hterm_eq e]
      let eqv_sub : {e' : LowEnv P k (TC.Dat k) // e' j₀ = some (Sum.inr LC.Lab1.idle)} ≃
          LowEnv Q k (TC.Dat k) :=
        { toFun := fun e' i => e'.1 (emb i)
          invFun := fun e'' => ⟨fun s => j.insertNth
            (α := fun _ => Option (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)))
            (some (Sum.inr LC.Lab1.idle)) e'' (Fin.cast hL s), by
            rw [← hj_eq]; dsimp only
            rw [show Fin.cast hL (Fin.cast hL.symm j) = j by ext; simp,
              Fin.insertNth_apply_same]⟩
          left_inv := fun ⟨e', he'⟩ => Subtype.ext <| by
            funext s; by_cases hs : Fin.cast hL s = j
            · dsimp only; rw [hs, Fin.insertNth_apply_same, ← he']; congr 1
              rw [← hj_eq]; ext; simpa using congrArg Fin.val hs.symm
            · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hs
              dsimp only; rw [← hi, Fin.insertNth_apply_succAbove]
              congr 1; ext; simpa [emb] using congrArg Fin.val hi
          right_inv := fun e'' => by
            funext i; dsimp only
            rw [show Fin.cast hL (emb i) = j.succAbove i by ext; simp [emb],
              Fin.insertNth_apply_succAbove] }
      have hdrop : ∑ e : LowEnv P k (TC.Dat k),
            ‖if e j₀ = some (Sum.inr .idle) then (Real.sqrt (1 - LP.r) : ℂ) *
                ((1 - GQ) *ᵥ fun e'' => if outActiveSet Q true e'' = act' then v' (o, ref, e'') else 0)
                  (fun i => e (emb i)) else 0‖ ^ 2 =
          ∑ e ∈ Finset.univ.filter (fun e : LowEnv P k (TC.Dat k) => e j₀ = some (Sum.inr .idle)),
            (1 - LP.r) *
              ‖((1 - GQ) *ᵥ fun e'' => if outActiveSet Q true e'' = act' then v' (o, ref, e'') else 0)
                (fun i => e (emb i))‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun e _ he => by
          have : e j₀ ≠ some (Sum.inr .idle) := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [this]]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [if_pos (Finset.mem_filter.mp he).2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (sub_nonneg.mpr LP.r_le)]
      have hinv : ∀ (e' : LowEnv P k (TC.Dat k)) (h : e' j₀ = some (Sum.inr LC.Lab1.idle)),
          (eqv_sub.symm (fun i => e' (emb i))).1 = e' :=
        fun e' h => congrArg Subtype.val (eqv_sub.symm_apply_apply ⟨e', h⟩)
      rw [hdrop, Finset.mul_sum]
      refine Finset.sum_bij (fun e' _ => fun i => e' (emb i))
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ h => by
          have := congrArg (fun x => (eqv_sub.symm x).1) h
          dsimp only at this
          rw [hinv e₁ (Finset.mem_filter.mp he₁).2, hinv e₂ (Finset.mem_filter.mp he₂).2] at this
          exact this)
        (fun e'' _ => ⟨(eqv_sub.symm e'').1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv_sub.symm e'').2⟩,
          eqv_sub.apply_symm_apply e''⟩)
        fun _ _ => rfl
    rw [hred]
    calc (1 - LP.r) * finalExp Q _ _ _ _
        ≤ (1 - LP.r) * (LP.r ^ act.card * (1 - LP.r) ^ m * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
          rw [← hcard_act]
          exact mul_le_mul_of_nonneg_left
            (ih Q act' sites' ℓ hact' hsites' hcard_diff (hcard_sites.le.trans hℓ) hℓn)
            (sub_nonneg.mpr LP.r_le)
      _ = LP.r ^ act.card * (1 - LP.r) ^ (m + 1) * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
          rw [pow_succ]; ring

private theorem sum_pow_mul_one_sub_pow {α : Type*} [DecidableEq α] (T : Finset α) (r : ℝ) :
    ∑ act ∈ T.powerset, r ^ act.card * (1 - r) ^ (T \ act).card = 1 := by
  have h := add_pow r (1 - r) T.card
  rw [show r + (1 - r) = 1 by ring, one_pow] at h
  have hbin : ∑ act ∈ T.powerset, r ^ act.card * (1 - r) ^ (T \ act).card =
      ∑ m ∈ Finset.range (T.card + 1),
        r ^ m * (1 - r) ^ (T.card - m) * (T.card.choose m : ℝ) := by
    calc ∑ act ∈ T.powerset, r ^ act.card * (1 - r) ^ (T \ act).card
        = ∑ m ∈ Finset.range (T.card + 1),
            ∑ act ∈ T.powersetCard m, r ^ act.card * (1 - r) ^ (T \ act).card := by
          symm
          rw [← Finset.sum_biUnion]
          · have hp : (Finset.range (T.card + 1)).biUnion (fun m => T.powersetCard m) = T.powerset := by
              ext s; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
                Finset.mem_powerset]
              exact ⟨fun ⟨_, _, hs, _⟩ => hs, fun hs => ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_card hs), hs, rfl⟩⟩
            rw [hp]
          · intro i _ j _ hij
            refine Finset.disjoint_left.mpr fun s hi hj =>
              hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
      _ = ∑ m ∈ Finset.range (T.card + 1),
            r ^ m * (1 - r) ^ (T.card - m) * (T.card.choose m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          calc ∑ act ∈ T.powersetCard m, r ^ act.card * (1 - r) ^ (T \ act).card
              = ∑ _act ∈ T.powersetCard m, r ^ m * (1 - r) ^ (T.card - m) := by
                refine Finset.sum_congr rfl fun act hact => ?_
                obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hact
                rw [hcard, Finset.card_sdiff_of_subset hsub, hcard]
            _ = r ^ m * (1 - r) ^ (T.card - m) * (T.card.choose m : ℝ) := by
                rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [hbin, ← h]

end LAppRetainedAux

private theorem LAppRetainedAux.kron_one_sub_le_sum {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (s : Finset γ) (Q D : CMatrix β) (F : γ → CMatrix β)
    (hQh : Q.IsHermitian) (hQp : Q * Q = Q) (hQD : Commute Q D)
    (hQF : ∀ c ∈ s, Commute Q (F c))
    (hsub : (1 : CMatrix β) - D ≤ ∑ c ∈ s, ((1 : CMatrix β) - F c)) :
    (1 : CMatrix (α × β)) - (1 : CMatrix α) ⊗ₖ (1 - Q * (1 - D)) ≤
      ∑ c ∈ s, ((1 : CMatrix α) ⊗ₖ Q) * ((1 : CMatrix (α × β)) - (1 : CMatrix α) ⊗ₖ F c) := by
  set S : CMatrix β := ∑ c ∈ s, ((1 : CMatrix β) - F c)
  have hQle : Q * (1 - D) ≤ Q * S := by
    rw [Matrix.le_iff, ← mul_sub]
    have hdiff := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hsub)
    have hS_comm : Commute Q S :=
      Commute.sum_right _ _ _ fun c hc => (Commute.one_right Q).sub_right (hQF c hc)
    have hQsum_comm : Commute Q (S - (1 - D)) :=
      hS_comm.sub_right ((Commute.one_right Q).sub_right hQD)
    have hEq : Q * (S - (1 - D)) = Qᴴ * (S - (1 - D)) * Q := by
      rw [hQh.eq, Matrix.mul_assoc, hQsum_comm.symm.eq, ← Matrix.mul_assoc, hQp]
    rw [hEq]
    exact hdiff.conjTranspose_mul_mul_same Q
  have hLHS : (1 : CMatrix (α × β)) - (1 : CMatrix α) ⊗ₖ (1 - Q * (1 - D)) =
      (1 : CMatrix α) ⊗ₖ (Q * (1 - D)) := by
    rw [LAppRetainedAux.one_sub_kron_one]; congr 1; exact sub_sub_cancel _ _
  have hRHS : ∑ c ∈ s, ((1 : CMatrix α) ⊗ₖ Q) * ((1 : CMatrix (α × β)) - (1 : CMatrix α) ⊗ₖ F c) =
      (1 : CMatrix α) ⊗ₖ (Q * S) := by
    rw [show Q * S = ∑ c ∈ s, Q * ((1 : CMatrix β) - F c) from Finset.mul_sum ..,
      LAppRetainedAux.kronecker_sum_r]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [LAppRetainedAux.one_sub_kron_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hLHS, hRHS, Matrix.le_iff, ← LAppRetainedAux.kronecker_sub_r]
  exact Matrix.PosSemidef.kronecker Matrix.PosSemidef.one
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hQle))

/-- Combined `[L9]` tail over all dyadic right siblings of every small outward activation slice
`act ⊆ slotSet P π` with `act.card ≤ outActMax LP π`. -/
theorem sum_normSq_dyadProj_tail_ψ_le [NeZero D] {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ act ∈ (slotSet P π).powerset.filter (fun act => act.card ≤ outActMax LP π),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k)
            (dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card))) *ᵥ
          (outActProjPsi P k (TC.Dat k) π act *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)) ω‖ ^ 2 ≤
      2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
  have hact_le_cube : ∀ act : Finset (Fin P.L), act.card ≤ outActMax LP π →
      act.card ≤ (2 ^ k) ^ 3 := by
    intro act ha
    have h1 : (act.card : ℝ) ≤ 2 * outLen LP π * (4 : ℝ) ^ k :=
      (Nat.cast_le.mpr ha).trans (Nat.floor_le (by have := outLen_pos LP π; positivity))
    have hyc : outLen LP π ≤ LP.c := by cases π <;> simp [outLen, LP.β_le_c]
    have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have h2 : (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by
      have hc := LP.c_le; have hα := cs.α_le_one
      have h2y : 2 * outLen LP π ≤ (2 : ℝ) ^ k := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
      rw [hN] at h1
      calc (act.card : ℝ) ≤ 2 * outLen LP π * ((2 : ℝ) ^ k) ^ 2 := h1
        _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_right h2y (sq_nonneg _)
        _ = ((2 : ℝ) ^ k) ^ 3 := by ring
    exact_mod_cast h2
  have hpow_le : ∀ act : Finset (Fin P.L), act.card ≤ outActMax LP π →
      2 ^ Nat.clog 2 act.card ≤ 2 * (2 ^ k) ^ 3 := by
    intro act ha
    have hc := hact_le_cube act ha
    rcases Nat.eq_zero_or_pos act.card with h0 | hp
    · rw [h0]; simp; have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have h2 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow 3 (2 ^ k) (by omega); omega
    · have hlt : 2 ^ Nat.clog 2 act.card ≤ 2 * act.card := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with h1 | h2
        · rw [← h1]; simp
        · have hcl : 1 ≤ Nat.clog 2 act.card := Nat.clog_pos (by norm_num) h2
          have hprev : 2 ^ (Nat.clog 2 act.card - 1) < act.card := by
            by_contra hge
            have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (not_lt.mp hge)
            omega
          have : 2 ^ Nat.clog 2 act.card = 2 * 2 ^ (Nat.clog 2 act.card - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hcl]
          omega
      omega
  have hstep : ∀ act ∈ (slotSet P π).powerset.filter (fun act => act.card ≤ outActMax LP π),
      ∑ ω : PsiCfg P k (TC.Dat k),
        ‖((1 - liftEnv P k (TC.Dat k)
            (dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card))) *ᵥ
          (outActProjPsi P k (TC.Dat k) π act *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)) ω‖ ^ 2 ≤
        ∑ jr ∈ (dyadPairs (Nat.clog 2 act.card)).toFinset,
          finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S π)
            (((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv P k (TC.Dat k) π act) *
              (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
                (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
                  (dyadicRight act jr.1 jr.2))) := by
    intro act hact
    set p := Nat.clog 2 act.card
    set D := dyadProjEnv P k (TC.Dat k) act p
    set Q := outActProjEnv P k (TC.Dat k) π act
    have hQD : Commute Q D :=
      (LAppRetainedAux.foldl_commute (dyadPairs p) _ _ 1 (Commute.one_left _) fun jr _ =>
        LAppRetainedAux.envJointSites_sectorProj_commute_outAct P _ _ π act).symm
    have hQh : Q.IsHermitian := by
      dsimp only [Q]; rw [outActProjEnv, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp
    have hQp : Q * Q = Q := by
      dsimp only [Q]; rw [outActProjEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext _; split_ifs <;> simp
    have hDh : D.IsHermitian := LAppRetainedAux.dyadProjEnv_isHermitian P act p
    have hDp : D * D = D := LAppRetainedAux.dyadProjEnv_mul_self P act p
    set G := 1 - Q * (1 - D)
    have hGh : G.IsHermitian := by
      refine Matrix.isHermitian_one.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (Matrix.isHermitian_one.sub hDh).eq,
        hQh.eq, ((Commute.one_right Q).sub_right hQD).symm.eq]
    have hGp : G * G = G := by
      have hPQ : Q * (1 - D) * (Q * (1 - D)) = Q * (1 - D) := by
        have hc : Commute Q (1 - D) := (Commute.one_right Q).sub_right hQD
        have hp : (1 - D) * (1 - D) = 1 - D := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hDp]; abel
        calc Q * (1 - D) * (Q * (1 - D)) = Q * ((1 - D) * Q) * (1 - D) := by simp only [Matrix.mul_assoc]
          _ = Q * (Q * (1 - D)) * (1 - D) := by rw [hc.symm.eq]
          _ = (Q * Q) * ((1 - D) * (1 - D)) := by simp only [Matrix.mul_assoc]
          _ = Q * (1 - D) := by rw [hQp, hp]
      change (1 - Q * (1 - D)) * (1 - Q * (1 - D)) = 1 - Q * (1 - D)
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPQ,
        Matrix.one_mul, sub_self, sub_zero]
    have h1G : (1 : CMatrix (PsiCfg P k (TC.Dat k))) - liftEnv P k (TC.Dat k) G =
        (1 - liftEnv P k (TC.Dat k) D) * outActProjPsi P k (TC.Dat k) π act := by
      rw [show G = 1 - Q * (1 - D) from rfl, outActProjPsi,
        show (1 : CMatrix (PsiCfg P k (TC.Dat k))) - liftEnv P k (TC.Dat k) D =
          liftEnv P k (TC.Dat k) (1 - D) by
          rw [show liftEnv P k (TC.Dat k) (1 - D) = liftEnv P k (TC.Dat k) 1 - liftEnv P k (TC.Dat k) D by
            ext ω₁ ω₂; simp [liftEnv]; split_ifs <;> simp, LAppRetainedAux.liftEnv_one],
        ← LAppRetainedAux.liftEnv_mul_eq,
        show (1 - D) * Q = Q * (1 - D) from ((Commute.one_left Q).sub_left hQD.symm).eq]
      ext ω₁ ω₂
      simp only [Matrix.sub_apply, Matrix.one_apply, liftEnv, Matrix.of_apply]
      by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
      · rw [if_pos h, if_pos h]
        by_cases he : ω₁.2.2 = ω₂.2.2
        · have : ω₁ = ω₂ := Prod.ext h.1 (Prod.ext h.2 he); simp [this, he]
        · have : ω₁ ≠ ω₂ := fun h' => he (congrArg (fun x => x.2.2) h'); simp [this, he]
      · have : ω₁ ≠ ω₂ := fun h' => h ⟨congrArg Prod.fst h', congrArg (fun x => x.2.1) h'⟩
        simp [this, h]
    have hGcomm : Commute G (baseEnvMask P (TC.Dat k) (fun _ => (SlotInsert.full : SlotInsert k))) := by
      have hsec_comm : ∀ (sites : Finset (Fin P.L)) (a : ℕ),
          Commute ((envJointSites P k (TC.Dat k)).sectorProj false a sites)
            (baseEnvMask P (TC.Dat k) (fun _ => (SlotInsert.full : SlotInsert k))) := by
        intro sites a
        classical
        refine LAppRetainedAux.baseEnvMask_full_commute_env P _ fun e₁ e₂ h0 i => ?_
        -- Reuse Nsym block-diagonality on okSlot
        have hok_write : ∀ (T : Finset (Fin P.L)) (g : T → TC.Dat k × TC.Dat k) (e : LowEnv P k (TC.Dat k)),
            (match P.pattern i, (envJointSites P k (TC.Dat k)).writeOn T g e i with
              | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
            (match P.pattern i, e i with
              | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) := by
          intro T g e
          unfold SiteFamily.writeOn
          have hok_step : ∀ (j : Fin P.L) (e' : LowEnv P k (TC.Dat k)) (v : TC.Dat k × TC.Dat k),
              (match P.pattern i, ((envJointSites P k (TC.Dat k)).lens j).set e' v i with
                | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
              (match P.pattern i, e' i with
                | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) := by
            intro j e' v
            by_cases hij : i = j
            · subst hij
              have hs : ((envJointSites P k (TC.Dat k)).lens i).set e' v i =
                  (slotTagLens P tagPJointLens i).option.set (e' i) v := by
                simp [envJointSites, TC.Lens.pi, Function.update_self]
              rw [hs]
              cases hpat : P.pattern i <;> cases he : e' i with
              | none => rfl
              | some x =>
                cases x with
                | inl l => cases hp : P.pattern i <;>
                    simp only [slotTagLens, TC.Lens.option, TC.Lens.sum, TC.Lens.empty, hp] <;> exact Iff.rfl
                | inr l => cases hp : P.pattern i <;>
                    simp only [slotTagLens, TC.Lens.option, TC.Lens.sum, TC.Lens.empty, hp] <;> exact Iff.rfl
            · simp [envJointSites, TC.Lens.pi, Function.update_of_ne hij]
          suffices h : ∀ (l : List T),
              (match P.pattern i, l.foldr (fun q e' => ((envJointSites P k (TC.Dat k)).lens q.1).set e' (g q)) e i with
                | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) ↔
              (match P.pattern i, e i with
                | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False) from h _
          intro l; induction l with
          | nil => rfl
          | cons q tl ih =>
            simp only [List.foldr_cons]
            exact (hok_step q.1 _ (g q)).trans ih
        by_contra hne
        let ok (e : LowEnv P k (TC.Dat k)) : Prop :=
          match P.pattern i, e i with
          | false, some (.inl _) => True | true, some (.inr _) => True | _, _ => False
        have hne' : ¬ (ok e₁ ↔ ok e₂) := by
          intro h; apply hne
          cases h1 : P.pattern i with
          | false =>
            cases h2 : e₁ i with
            | none => cases h3 : e₂ i with
              | none => exact Iff.rfl
              | some y => cases y <;> simp [ok, h1, h2, h3] at h ⊢
            | some x => cases x <;> cases h3 : e₂ i with
              | none => simp [ok, h1, h2, h3] at h ⊢
              | some y => cases y <;> simp [ok, h1, h2, h3] at h ⊢
          | true =>
            cases h2 : e₁ i with
            | none => cases h3 : e₂ i with
              | none => exact Iff.rfl
              | some y => cases y <;> simp [ok, h1, h2, h3] at h ⊢
            | some x => cases x <;> cases h3 : e₂ i with
              | none => simp [ok, h1, h2, h3] at h ⊢
              | some y => cases y <;> simp [ok, h1, h2, h3] at h ⊢
        have hN_comm : Commute ((envJointSites P k (TC.Dat k)).Nsym false (a + 1) sites)
            (Matrix.diagonal fun e : LowEnv P k (TC.Dat k) => if ok e then (1 : ℂ) else 0) := by
          change _ * Matrix.diagonal _ = Matrix.diagonal _ * _
          ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          by_cases hxy : ok x ↔ ok y
          · simp [hxy, mul_comm]
          · have hN0 : (envJointSites P k (TC.Dat k)).Nsym false (a + 1) sites x y = 0 := by
              rw [SiteFamily.Nsym_def, Matrix.sum_apply]
              refine Finset.sum_eq_zero fun T _ => ?_
              rw [SiteFamily.symProjAt, TC.Lens.op_apply]
              cases hl : ((envJointSites P k (TC.Dat k)).lensOn T).link x y with
              | none => rfl
              | some p =>
                exfalso; apply hxy
                have ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff
                  ((envJointSites P k (TC.Dat k)).lensOn_lawful T)).mp hl
                rw [← hset]; simp only [SiteFamily.lensOn]
                split_ifs
                · exact (hok_write T p.2 x).symm
                · rfl
            simp [hN0]
        have hP_comm := nullProj_commute hN_comm
        have hcomm_eq := congrFun (congrFun hP_comm.eq e₁) e₂
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm_eq
        simp only [SiteFamily.sectorProj_def] at h0
        by_cases h1 : ok e₁
        · have h2 : ¬ ok e₂ := fun h2 => hne' ⟨fun _ => h2, fun _ => h1⟩
          simp [h1, h2] at hcomm_eq; exact h0 hcomm_eq.symm
        · have h2 : ok e₂ := by by_contra h2; exact hne' ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          simp [h1, h2] at hcomm_eq; exact h0 hcomm_eq
      have hD_comm : Commute D (baseEnvMask P (TC.Dat k) (fun _ => (SlotInsert.full : SlotInsert k))) :=
        LAppRetainedAux.foldl_commute (dyadPairs p) _ _ 1 (Commute.one_left _) fun jr _ => hsec_comm _ _
      have hQ_comm : Commute Q (baseEnvMask P (TC.Dat k) (fun _ => (SlotInsert.full : SlotInsert k))) :=
        LAppRetainedAux.baseEnvMask_full_commute_env P Q fun e₁ e₂ h0 _ => by
          by_cases he : e₁ = e₂
          · subst he; rfl
          · exfalso; apply h0; simp [Q, outActProjEnv, Matrix.diagonal_apply_ne _ he]
      exact (Commute.one_left _).sub_left (hQ_comm.mul_left ((Commute.one_left _).sub_left hD_comm))
    have hbridge := normSq_one_sub_liftEnv_mulVec_ψ_le P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c)
      (LP.η LP.c) LP.r π θ (validBaseCfg_full P) hGh hGp hGcomm
    rw [basePsiMask_full_mulVec_ψ, h1G] at hbridge
    simp_rw [Matrix.mulVec_mulVec]
    refine hbridge.trans ?_
    have hunion : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G ≤
        ∑ jr ∈ (dyadPairs p).toFinset,
          ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *
            (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
              (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
                (dyadicRight act jr.1 jr.2)) := by
      have hsub := LAppRetainedAux.one_sub_foldl_le_sum (dyadPairs p)
        (fun jr => (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
          (dyadicRight act jr.1 jr.2))
        1 Matrix.isHermitian_one (Matrix.one_mul 1)
        (fun _ _ => (envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _)
        (fun _ _ => (envJointSites P k (TC.Dat k)).sectorProj_mul_self _ _ _)
        (fun a _ b _ => LAppRetainedAux.dyadProjEnv_commute_factors P act a b)
        (fun _ _ => Commute.one_left _)
      simp only [sub_self, zero_add] at hsub
      have hsub' : (1 : CMatrix (LowEnv P k (TC.Dat k))) - D ≤
          ∑ jr ∈ (dyadPairs p).toFinset,
            ((1 : CMatrix (LowEnv P k (TC.Dat k))) -
              (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
                (dyadicRight act jr.1 jr.2)) := by
        refine hsub.trans ?_
        have hnodup : (dyadPairs p).Nodup := by
          rw [dyadPairs, List.nodup_flatMap]
          refine ⟨fun j _ => List.nodup_range.map (fun r₁ r₂ h => (Prod.mk.inj h).2),
            List.nodup_range.imp fun {j₁ j₂} hne => fun jr h1 h2 => by
              obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp h1
              obtain ⟨r₂, _, h⟩ := List.mem_map.mp h2
              exact hne (Prod.mk.inj h).1.symm⟩
        rw [List.sum_toFinset _ hnodup]
      exact LAppRetainedAux.kron_one_sub_le_sum (dyadPairs p).toFinset Q D
        (fun jr => (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
          (dyadicRight act jr.1 jr.2))
        hQh hQp hQD
        (fun jr _ => (LAppRetainedAux.envJointSites_sectorProj_commute_outAct P _ _ π act).symm)
        hsub'
    rw [← finalExp_sum]
    exact finalExp_mono P _ _ (LC.basisInput S π) hunion
  refine (Finset.sum_le_sum hstep).trans ?_
  have hjr_len : ∀ act ∈ (slotSet P π).powerset.filter (fun act => act.card ≤ outActMax LP π),
      ((dyadPairs (Nat.clog 2 act.card)).toFinset.card : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ 3 := by
    intro act ha
    have h1 := (List.toFinset_card_le (dyadPairs (Nat.clog 2 act.card))).trans
      (dyadPairs_length_le (Nat.clog 2 act.card))
    have h2 := hpow_le act (Finset.mem_filter.mp ha).2
    exact_mod_cast h1.trans h2
  have hjr_ell : ∀ act ∈ (slotSet P π).powerset.filter (fun act => act.card ≤ outActMax LP π),
      ∀ jr ∈ (dyadPairs (Nat.clog 2 act.card)).toFinset,
      2 ^ jr.1 ≤ 2 * (2 ^ k) ^ 3 := by
    intro act ha jr hjr
    have hm := List.mem_toFinset.mp hjr
    rw [dyadPairs, List.mem_flatMap] at hm
    obtain ⟨j, hj, hrm⟩ := hm
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrm
    have hjlt : j < Nat.clog 2 act.card := List.mem_range.mp hj
    exact (Nat.pow_le_pow_right (by norm_num) hjlt.le).trans (hpow_le act (Finset.mem_filter.mp ha).2)
  cases π
  · -- π = false: box A has r = 1, so only act = slotSet P false is nonzero.
    refine (Finset.sum_le_sum (g := fun act =>
      if act = slotSet P false then
        2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)
      else 0) fun act hact => ?_).trans ?_
    · show ∑ jr ∈ (dyadPairs (Nat.clog 2 act.card)).toFinset, _ ≤
        if act = slotSet P false then
          2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)
        else 0
      by_cases heq : act = slotSet P false
      · rw [if_pos heq]
        refine (Finset.sum_le_sum fun jr hjr => ?_).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hjr_len act hact) (by positivity))
        have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
        have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
        have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
        have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
        have hVA := LC.boxA1_iso S hpA hηA θ
        have hVB := LC.boxB1_iso S hpB hηB ⟨LP.r_pos.le, LP.r_le⟩ θ
        set G := (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
          (dyadicRight act jr.1 jr.2)
        set Q := outActProjEnv P k (TC.Dat k) false act
        have hle1 : ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤
            1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G := by
          have hcomm := (Commute.one_right Q).sub_right
            (LAppRetainedAux.envJointSites_sectorProj_commute_outAct P
              (dyadicRight act jr.1 jr.2) (jointRow (2 ^ k) (2 ^ jr.1)) false act).symm
          have h1G_eq : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
              (1 : CMatrix (LC.Ref k)) ⊗ₖ (1 - G) := by
            ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩; by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂ <;>
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hr, he]
          rw [h1G_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.le_iff,
            ← LAppRetainedAux.kronecker_sub_r]
          refine Matrix.PosSemidef.kronecker Matrix.PosSemidef.one ?_
          rw [show (1 - G) - Q * (1 - G) = (1 - Q) * (1 - G) by simp [Matrix.sub_mul]]
          have hQp : (1 - Q) * (1 - Q) = 1 - Q := by
            have : Q * Q = Q := by
              rw [show Q = outActProjEnv P k (TC.Dat k) false act from rfl,
                outActProjEnv, Matrix.diagonal_mul_diagonal]; congr 1; funext _; split_ifs <;> simp
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, this]; abel
          have hQh : (1 - Q).IsHermitian :=
            Matrix.isHermitian_one.sub (by
              rw [show Q = outActProjEnv P k (TC.Dat k) false act from rfl,
                outActProjEnv, Matrix.isHermitian_diagonal_iff]; intro _; split_ifs <;> simp)
          have hGp : (1 - G) * (1 - G) = 1 - G := by
            have hGG : G * G = G := (envJointSites P k (TC.Dat k)).sectorProj_mul_self _ _ _
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hGG]; abel
          have hGh : (1 - G).IsHermitian :=
            Matrix.isHermitian_one.sub ((envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _)
          have hc : Commute (1 - Q) (1 - G) := (Commute.one_left _).sub_left hcomm
          exact TC.posSemidef_of_isProj
            (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hGh.eq, hQh.eq, hc.symm.eq])
            (by calc (1 - Q) * (1 - G) * ((1 - Q) * (1 - G))
                  = (1 - Q) * ((1 - G) * (1 - Q)) * (1 - G) := by simp only [Matrix.mul_assoc]
                _ = (1 - Q) * ((1 - Q) * (1 - G)) * (1 - G) := by rw [hc.symm.eq]
                _ = ((1 - Q) * (1 - Q)) * ((1 - G) * (1 - G)) := by simp only [Matrix.mul_assoc]
                _ = (1 - Q) * (1 - G) := by rw [hQp, hGp])
        refine (finalExp_mono P _ _ (LC.basisInput S false) hle1).trans ?_
        let g : Fin P.L → TC.Lens (LC.Lab1 k (TC.Dat k) ⊕ LC.Lab1 k (TC.Dat k)) (TC.Dat k × TC.Dat k) :=
          slotTagLens P tagPJointLens
        have hg : ∀ s, (g s).Lawful := fun s => slotTagLens_lawful P tagPJointLens_lawful s
        have hW : Fintype.card (TC.Dat k × TC.Dat k) = (2 ^ k) ^ 2 := by
          simp [TC.Dat, sq, ← pow_add]
        have heff : ∀ s ∈ dyadicRight act jr.1 jr.2,
            EffectLE (P.slotKraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
              (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) s) (g s)
              (1 / ((2 ^ k : ℕ) : ℝ)) := fun s hs => by
          have hmem : s ∈ slotSet P false := heq ▸ dyadicSlotSet_subset act _ _ hs
          have hpat : P.pattern s = false := mem_slotSet.mp hmem
          rw [show g s = tagPJointLens.sum TC.Lens.empty by simp [g, slotTagLens, hpat]]
          refine EffectLE.slot_of_false hpat ?_
          simpa [LC.boxA1, Nat.cast_pow] using
            box1_tagPJoint_effectLE S (LP.p LP.β) hηA zero_le_one θ.Xh θ.Zh θ.UA
        have htail := joint_row_tail_weighted P _ _ hVA hVB g hg hW zero_le_one
          (dyadicRight act jr.1 jr.2) heff
          (by rw [mul_one]; exact_mod_cast dyadicRight_card_le act jr.1 jr.2)
          (hjr_ell act hact jr hjr) (LC.basisInput S false)
        rw [LC.basisInput_norm S false, mul_one] at htail
        have hge : 32 * 2 ^ k ≤ jointRow (2 ^ k) (2 ^ jr.1) := by
          have hj := le_jointRow (2 ^ k) (2 ^ jr.1)
          rw [Cj_eq, Nat.cast_ofNat] at hj
          have : (32 : ℝ) * (2 ^ k : ℕ) ≤ (jointRow (2 ^ k) (2 ^ jr.1) : ℝ) := by
            have hsq : 0 ≤ Real.sqrt (((2 ^ k : ℕ) : ℝ) * ((2 ^ jr.1 : ℕ) : ℝ)) :=
              Real.sqrt_nonneg _
            push_cast at hj hsq ⊢
            linarith
          exact_mod_cast this
        have htail' : finalExp P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
            (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S false)
            (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) ≤ (1 / 2 : ℝ) ^ (jointRow (2 ^ k) (2 ^ jr.1) + 1) := by
          simpa [G, g, slotFamily_joint_sectorProj_eq] using htail
        exact htail'.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      · rw [if_neg heq]
        have hsub : act ⊆ slotSet P false := Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1
        have hss : (slotSet P false \ act).Nonempty :=
          Finset.sdiff_nonempty.mpr fun h => heq (Finset.Subset.antisymm hsub h)
        obtain ⟨j₀, hj₀⟩ := hss
        refine le_of_eq (Finset.sum_eq_zero fun jr _ => ?_)
        have hv0 : ∀ (o : (Fin 2 × Fin D) × P.Junk) (ref : LC.Ref k) (e : LowEnv P k (TC.Dat k)),
            outActiveSet P false e = act →
            LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
              (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S false) (o, ref, e) = 0 := by
          intro o ref e ho
          cases he : e j₀ with
          | none => exact LC.final_apply_of_eq_none _ _ _ _ he
          | some x =>
            have hpat := mem_slotSet.mp (Finset.mem_sdiff.mp hj₀).1
            have hna : j₀ ∉ outActiveSet P false e := ho ▸ (Finset.mem_sdiff.mp hj₀).2
            cases x with
            | inl l =>
              have hl : l = .idle := by
                cases l <;> first | rfl | (
                  exfalso; exact hna (Finset.mem_filter.mpr
                    ⟨(Finset.mem_sdiff.mp hj₀).1, by simp [he, slotTagLens, hpat, TC.Lens.sum, activeTagLens]⟩))
              subst hl
              by_cases hn : ∃ s, e s = none
              · obtain ⟨s, hs⟩ := hn; exact LC.final_apply_of_eq_none _ _ _ _ hs
              · push_neg at hn
                let f := fun s => (e s).get (Option.isSome_iff_ne_none.mpr (hn s))
                have hf : e = fun s => some (f s) := by funext s; simp [f]
                have hfj : f j₀ = Sum.inl .idle := by
                  have := congrFun hf j₀; rw [he] at this; exact Option.some.inj this.symm
                rw [hf, LC.final_apply_some]
                refine Finset.sum_eq_zero fun i _ => ?_
                suffices hk : P.kraus (TC.krausOf (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso)
                    (TC.krausOf (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso) (f, o.2) o.1 i = 0 by
                  rw [hk, zero_mul]
                have hpref0 : ∀ t, j₀.val < t →
                    P.prefixOp (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).kraus
                      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).kraus f t = 0 := by
                  intro t ht; induction t with
                  | zero => omega
                  | succ t ih =>
                    by_cases htl : t < P.L
                    · rw [P.prefixOp_succ _ _ f htl]
                      by_cases htj : t = j₀.val
                      · have : (⟨t, htl⟩ : Fin P.L) = j₀ := Fin.ext htj
                        rw [this, TC.Protocol.stepOp, TC.Protocol.slotKraus, hpat, hfj,
                          TC.Protocol.boxKraus_false_inl]
                        simp [LC.boxA1, LC.kraus_box1_idle]
                      · rw [ih (by omega), Matrix.mul_zero]
                    · rw [P.prefixOp_succ_of_le _ _ f (not_lt.mp htl)]; exact ih (by omega)
                simp [TC.Protocol.kraus_apply, TC.Protocol.pathOp, hpref0 P.L j₀.isLt]
            | inr l =>
              by_cases hn : ∃ s, e s = none
              · obtain ⟨s, hs⟩ := hn; exact LC.final_apply_of_eq_none _ _ _ _ hs
              · push_neg at hn
                let f := fun s => (e s).get (Option.isSome_iff_ne_none.mpr (hn s))
                have hf : e = fun s => some (f s) := by funext s; simp [f]
                have hfj : f j₀ = Sum.inr l := by
                  have := congrFun hf j₀; rw [he] at this; exact Option.some.inj this.symm
                rw [hf, LC.final_apply_some]
                refine Finset.sum_eq_zero fun i _ => ?_
                have hpref0 : ∀ t, j₀.val < t →
                    P.prefixOp (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).kraus
                      (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).kraus f t = 0 := by
                  intro t ht; induction t with
                  | zero => omega
                  | succ t ih =>
                    by_cases htl : t < P.L
                    · rw [P.prefixOp_succ _ _ f htl]
                      by_cases htj : t = j₀.val
                      · have : (⟨t, htl⟩ : Fin P.L) = j₀ := Fin.ext htj
                        rw [this, TC.Protocol.stepOp, TC.Protocol.slotKraus, hpat, hfj,
                          TC.Protocol.boxKraus_false_inr, Matrix.zero_kronecker, Matrix.mul_zero,
                          Matrix.zero_mul]
                      · rw [ih (by omega), Matrix.mul_zero]
                    · rw [P.prefixOp_succ_of_le _ _ f (not_lt.mp htl)]; exact ih (by omega)
                simp [TC.Protocol.kraus_apply, TC.Protocol.pathOp, hpref0 P.L j₀.isLt]
        simp only [finalExp]
        have hzero : LC.lift P (((1 : CMatrix (LC.Ref k)) ⊗ₖ outActProjEnv P k (TC.Dat k) false act) *
            (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ
              (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
                (dyadicRight act jr.1 jr.2))) *ᵥ
            LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
              (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S false) = 0 := by
          set Q := outActProjEnv P k (TC.Dat k) false act
          set G := (envJointSites P k (TC.Dat k)).sectorProj false (jointRow (2 ^ k) (2 ^ jr.1))
            (dyadicRight act jr.1 jr.2)
          have hcomm : Commute Q (1 - G) := (Commute.one_right Q).sub_right
            (LAppRetainedAux.envJointSites_sectorProj_commute_outAct P
              (dyadicRight act jr.1 jr.2) (jointRow (2 ^ k) (2 ^ jr.1)) false act).symm
          have hswap : ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) * (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) =
              (1 - (1 : CMatrix (LC.Ref k)) ⊗ₖ G) * ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) := by
            have : (1 : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) - (1 : CMatrix (LC.Ref k)) ⊗ₖ G =
                (1 : CMatrix (LC.Ref k)) ⊗ₖ (1 - G) := by
              ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩; by_cases hr : r₁ = r₂ <;> by_cases he : e₁ = e₂ <;>
                simp [Matrix.kroneckerMap_apply, hr, he]
            rw [this, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm.eq]
          rw [hswap, LC.lift_mul, ← Matrix.mulVec_mulVec]
          have hQv0 : LC.lift P ((1 : CMatrix (LC.Ref k)) ⊗ₖ Q) *ᵥ
              LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) θ).iso
                (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r θ).iso (LC.basisInput S false) = 0 := by
            funext ⟨o, ref, e⟩
            simp only [LC.lift, Q, outActProjEnv, Matrix.mulVec, dotProduct, Pi.zero_apply]
            refine Finset.sum_eq_zero fun x _ => ?_
            rcases x with ⟨o', r', e'⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
            by_cases ho : o = o'
            · subst ho; by_cases hr : ref = r'
              · subst hr; by_cases he : e = e'
                · subst he; simp only [↓reduceIte, one_mul]
                  split_ifs with hact_eq
                  · rw [hv0 o ref e hact_eq, mul_zero]
                  · simp
                · simp [he]
              · simp [hr]
            · simp [ho]
          rw [hQv0, Matrix.mulVec_zero]
        rw [hzero, dotProduct_zero, Complex.zero_re]
    · by_cases hm : slotSet P false ∈ (slotSet P false).powerset.filter (fun act => act.card ≤ outActMax LP false)
      · rw [Finset.sum_ite_eq' _ _ _]; simp [hm]
      · rw [Finset.sum_ite_eq' _ _ _]; simp [hm]
  · -- π = true: condition on active subset act ⊆ slotSet P true using finalExp_erase_idle_le.
    calc _ ≤ ∑ act ∈ (slotSet P true).powerset.filter (fun act => act.card ≤ outActMax LP true),
            (LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card) *
              (2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) :=
          Finset.sum_le_sum fun act hact =>
            (Finset.sum_le_sum fun jr hjr =>
              LAppRetainedAux.finalExp_erase_idle_le LP S θ (slotSet P true \ act).card P act
                (dyadicRight act jr.1 jr.2) (2 ^ jr.1)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1)
                (dyadicSlotSet_subset act _ _) rfl (dyadicRight_card_le act jr.1 jr.2)
                (hjr_ell act hact jr hjr)).trans <| by
              rw [Finset.sum_const, nsmul_eq_mul]
              calc ((dyadPairs (Nat.clog 2 act.card)).toFinset.card : ℝ) *
                      (LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card *
                        (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1))
                  ≤ (2 * ((2 : ℝ) ^ k) ^ 3) *
                      (LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card *
                        (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) :=
                    mul_le_mul_of_nonneg_right (hjr_len act hact) (by
                      have := LP.r_pos.le; have := sub_nonneg.mpr LP.r_le; positivity)
                _ = (LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card) *
                      (2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by ring
      _ = (∑ act ∈ (slotSet P true).powerset.filter (fun act => act.card ≤ outActMax LP true),
            LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card) *
              (2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) :=
          (Finset.sum_mul ..).symm
      _ ≤ 1 * (2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
          have hsum1 : ∑ act ∈ (slotSet P true).powerset.filter (fun act => act.card ≤ outActMax LP true),
                LP.r ^ act.card * (1 - LP.r) ^ (slotSet P true \ act).card ≤ 1 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              have := LP.r_pos.le; have := sub_nonneg.mpr LP.r_le; positivity).trans_eq
              (LAppRetainedAux.sum_pow_mul_one_sub_pow (slotSet P true) LP.r)
          exact mul_le_mul_of_nonneg_right hsum1 (by positivity)
      _ = 2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := one_mul _

end DyadProj

/-! ### Difference bounds for the two terms of `eq:splitweights` -/

section SplitBounds

variable {D k : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

theorem first_term_diff_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
            ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ
              ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                (braFO P k (TC.Dat k) s *ᵥ
                  ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))))) ω''‖ ^ 2) ≤
      retErrFirst cs.lam cs.α k *
        Real.sqrt (∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2) +
      Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 *
        ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))) := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  set a : ℕ := jointRow (2 ^ k) (effMB LP)
  set mMax : ℕ := retCountMax cs k
  set GE := (envJointSites P k (TC.Dat k)).sectorProj false a (slotSet P π)
  set G := midJointSectorProj P k (TC.Dat k) a (slotSet P π)
  set RE := retCountLEEnv P k (TC.Dat k) (slotSet P (!π)) mMax
  have hGh : G.IsHermitian := by
    dsimp only [G]
    rw [midJointSectorProj, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      ((envJointSites P k (TC.Dat k)).sectorProj_isHermitian _ _ _).eq]
  have hGp : G * G = G := by
    simp only [G, midJointSectorProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (envJointSites P k (TC.Dat k)).sectorProj_mul_self]
  have hG_D : Commute G ((midRegs P k (TC.Dat k)).op1 .ref D₀) := by
    change G * (midRegs P k (TC.Dat k)).op1 .ref D₀ = (midRegs P k (TC.Dat k)).op1 .ref D₀ * G
    rw [show G = (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ ((1 : CMatrix (LC.Ref k)) ⊗ₖ GE) from rfl,
      midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h), TC.Regs.refEnv_op1_ref]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  let Rs_s (s : Fin P.L) := retCountLEProj P k (TC.Dat k) ((slotSet P (!π)).filter (· < s)) mMax
  have hG_Rs : ∀ s, Commute G (Rs_s s) := fun s =>
    midJointSectorProj_commute_retCountLEProj P
      (Finset.disjoint_left.mpr fun j hjO hjR =>
        ne_of_mem_slotSet_ne (by cases π <;> decide) (Finset.mem_filter.mp hjR).1 hjO rfl)
      a mMax
  have hRs_D : ∀ s, Commute (Rs_s s) ((midRegs P k (TC.Dat k)).op1 .ref D₀) := fun s =>
    retCountLEProj_commute_op1 P _ mMax .ref D₀
  let T (s t : Fin P.L) : Matrix (RestCfg P k (TC.Dat k)) (MidCfg P k (TC.Dat k)) ℂ :=
    braPair P k (TC.Dat k) t * (midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *
      (1 - RsMid P k (TC.Dat k) π cs.lam s)
  let z (s : Fin P.L) : MidCfg P k (TC.Dat k) → ℂ :=
    (midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)
  have hsplit_vec : ∀ s t,
      T s t *ᵥ z s = T s t *ᵥ ((G * Rs_s s) *ᵥ z s) + T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s) := by
    intro s t; rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have hmink : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ z s) ω''‖ ^ 2) ≤
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ ((G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2) +
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2) := by
    let idx := {s : Fin P.L // s ∈ slotSet P (!π)} × {t : Fin P.L // t ∈ slotSet P π} ×
      RestCfg P k (TC.Dat k)
    let f₁ : idx → ℂ := fun q => (T q.1.1 q.2.1.1 *ᵥ ((G * Rs_s q.1.1) *ᵥ z q.1.1)) q.2.2
    let f₂ : idx → ℂ := fun q => (T q.1.1 q.2.1.1 *ᵥ ((1 - G * Rs_s q.1.1) *ᵥ z q.1.1)) q.2.2
    have hsum_eq : ∀ (g : Fin P.L → Fin P.L → RestCfg P k (TC.Dat k) → ℂ),
        ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'', ‖g s t ω''‖ ^ 2 =
          ∑ q : idx, ‖g q.1.1 q.2.1.1 q.2.2‖ ^ 2 := fun g => by
      symm
      dsimp only [idx]
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans
        (Finset.sum_coe_sort (slotSet P (!π)) (fun s => ∑ t ∈ slotSet P π, ∑ ω'', ‖g s t ω''‖ ^ 2))
      rw [Fintype.sum_prod_type]
      exact Finset.sum_coe_sort (slotSet P π) (fun t => ∑ ω'', ‖g s.1 t ω''‖ ^ 2)
    rw [hsum_eq (fun s t ω'' => (T s t *ᵥ z s) ω''),
      hsum_eq (fun s t ω'' => (T s t *ᵥ ((G * Rs_s s) *ᵥ z s)) ω''),
      hsum_eq (fun s t ω'' => (T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s)) ω'')]
    have hadd : (fun q : idx => ‖(T q.1.1 q.2.1.1 *ᵥ z q.1.1) q.2.2‖ ^ 2) =
        fun q => ‖f₁ q + f₂ q‖ ^ 2 := by
      funext q; congr 2; exact congrFun (hsplit_vec q.1.1 q.2.1.1) q.2.2
    rw [show (∑ q : idx, ‖(T q.1.1 q.2.1.1 *ᵥ z q.1.1) q.2.2‖ ^ 2) =
      ∑ q : idx, ‖f₁ q + f₂ q‖ ^ 2 from by rw [hadd]]
    exact LAppRetainedAux.normSq_sqrt_add_le f₁ f₂
  have hterm1 : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ ((G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2) ≤
      retErrFirst cs.lam cs.α k *
        Real.sqrt (∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2) := by
    have hper_s : ∀ s ∈ slotSet P (!π),
        ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(T s t *ᵥ ((G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2 ≤
        (retErrFirst cs.lam cs.α k) ^ 2 * ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 := by
      intro s hs
      have h1 := first_term_le P hPB hs Finset.Subset.rfl a mMax (retCountMax_le cs k)
        cs.lam_pos.le cs.lam_le_one hE (z s)
      have hz_le : ∑ ω' : MidCfg P k (TC.Dat k), ‖z s ω'‖ ^ 2 ≤
          ∑ ω' : MidCfg P k (TC.Dat k), ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 := by
        simpa only [one_pow, one_mul] using LAppRetainedAux.normSq_mul_le_of_norm_le
          ((midRegs P k (TC.Dat k)).op1 .ref D₀)
          zero_le_one ((norm_midRegs_op1_le P .ref D₀).trans hD) (braFO P k (TC.Dat k) s *ᵥ v)
      have hfac : 9 * (cs.lam + (a : ℝ) / (4 : ℝ) ^ k) ≤ (retErrFirst cs.lam cs.α k) ^ 2 := by
        unfold retErrFirst
        have hpos : 0 ≤ cs.lam + 32 * Real.sqrt cs.α + 33 / (2 : ℝ) ^ k := by
          have := cs.lam_pos.le; positivity
        rw [mul_pow, Real.sq_sqrt hpos]
        have := jointRow_effMB_div_le LP
        linarith
      have hLHS_eq : ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(T s t *ᵥ ((G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2 =
          ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
              ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ
                ((G * Rs_s s) *ᵥ z s)))) ω''‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω'' _ => ?_
        simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hLHS_eq]
      exact h1.trans (mul_le_mul hfac hz_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    have hsum := Finset.sum_le_sum hper_s
    rw [← Finset.mul_sum] at hsum
    have hpos : 0 ≤ retErrFirst cs.lam cs.α k := by unfold retErrFirst; positivity
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
  have hterm2 : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2) ≤
      Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 *
        ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))) := by
    refine Real.sqrt_le_sqrt ?_
    have hper_s : ∀ s ∈ slotSet P (!π),
        ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2 ≤
        2 * ((slotSet P π).card : ℝ) *
          ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) := by
      intro s hs
      have hT_le : ∀ (w : MidCfg P k (TC.Dat k) → ℂ),
          ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k), ‖(T s t *ᵥ w) ω''‖ ^ 2 ≤
            ((slotSet P π).card : ℝ) * ∑ ω' : MidCfg P k (TC.Dat k), ‖w ω'‖ ^ 2 := by
        intro w
        have hEq : ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k), ‖(T s t *ᵥ w) ω''‖ ^ 2 =
            ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
              ‖(braPair P k (TC.Dat k) t *ᵥ ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
                ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ w))) ω''‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω'' _ => ?_
          simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hEq]
        refine (sum_normSq_braPair_mulVec_le_card P (slotSet P π) _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hE_le : ‖(midRegs P k (TC.Dat k)).op1 .out E₀ᵀ‖ ≤ 1 := by
          refine (norm_midRegs_op1_le P .out E₀ᵀ).trans ?_
          have ht : ‖E₀ᵀ‖ ≤ ‖E₀‖ := by
            -- transpose preserves L2 operator norm
            rw [Matrix.l2_opNorm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E₀) fun x => ?_
            have hconj := Matrix.l2_opNorm_mulVec E₀ᴴ (WithLp.toLp 2 (star x.ofLp))
            have hnorm_s : ‖WithLp.toLp 2 (star x.ofLp)‖ = ‖x‖ := by
              rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
                EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              congr 1; exact Finset.sum_congr rfl fun i _ => by simp
            have hvec_s : ∀ i, (E₀ᵀ *ᵥ x.ofLp) i = star ((E₀ᴴ *ᵥ star x.ofLp) i) := fun i => by
              simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply]
            have hnorm_v : ‖Matrix.toEuclideanLin E₀ᵀ x‖ =
                ‖Matrix.toEuclideanLin E₀ᴴ (WithLp.toLp 2 (star x.ofLp))‖ := by
              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hvec_s, norm_star]
            change ‖Matrix.toEuclideanLin E₀ᵀ x‖ ≤ ‖E₀‖ * ‖x‖
            rw [hnorm_v]; exact hconj.trans (by rw [Matrix.l2_opNorm_conjTranspose, hnorm_s])
          exact ht.trans hE
        have h1 := LAppRetainedAux.normSq_mul_le_of_norm_le ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ)
          zero_le_one hE_le ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ w)
        have h2 := LAppRetainedAux.normSq_mul_le_of_norm_le (1 - RsMid P k (TC.Dat k) π cs.lam s)
          zero_le_one (norm_one_sub_RsMid_le P π cs.lam_pos.le cs.lam_le_one s) w
        linarith
      refine (hT_le _).trans ?_
      rw [show 2 * ((slotSet P π).card : ℝ) *
          ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) =
        ((slotSet P π).card : ℝ) *
          (2 * ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hdecomp : (1 - G * Rs_s s) *ᵥ z s =
          (1 - G) *ᵥ z s + G *ᵥ ((1 - Rs_s s) *ᵥ z s) := by
        rw [show 1 - G * Rs_s s = (1 - G) + G * (1 - Rs_s s) by
          simp [Matrix.mul_sub], Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      have h2sq : ∑ ω', ‖((1 - G * Rs_s s) *ᵥ z s) ω'‖ ^ 2 ≤
          2 * ∑ ω', ‖((1 - G) *ᵥ z s) ω'‖ ^ 2 +
            2 * ∑ ω', ‖(G *ᵥ ((1 - Rs_s s) *ᵥ z s)) ω'‖ ^ 2 := by
        rw [hdecomp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω' _ => ?_
        have h1 := norm_add_le (((1 - G) *ᵥ z s) ω') ((G *ᵥ ((1 - Rs_s s) *ᵥ z s)) ω')
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [Pi.add_apply]
        nlinarith [sq_nonneg (‖((1 - G) *ᵥ z s) ω'‖ - ‖(G *ᵥ ((1 - Rs_s s) *ᵥ z s)) ω'‖)]
      have hpart1 : ∑ ω', ‖((1 - G) *ᵥ z s) ω'‖ ^ 2 ≤ (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by
        have hs_n : s ∉ slotSet P π := fun h => ne_of_mem_slotSet_ne (by cases π <;> simp) hs h rfl
        have hcomm : (1 - G) * (midRegs P k (TC.Dat k)).op1 .ref D₀ =
            (midRegs P k (TC.Dat k)).op1 .ref D₀ * (1 - G) :=
          ((Commute.one_left _).sub_left hG_D).eq
        have hpush : (1 - G) *ᵥ z s = (midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
            (braFO P k (TC.Dat k) s *ᵥ ((1 - liftEnv P k (TC.Dat k) GE) *ᵥ v)) := by
          simp only [z, Matrix.mulVec_mulVec]
          congr 1; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]; congr 1
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            braFO_mul_liftEnv_joint P hs_n a]
        rw [hpush]
        calc ∑ ω', ‖((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ _) ω'‖ ^ 2
            ≤ 1 ^ 2 * ∑ ω', ‖(braFO P k (TC.Dat k) s *ᵥ _) ω'‖ ^ 2 :=
              LAppRetainedAux.normSq_mul_le_of_norm_le _ zero_le_one
                ((norm_midRegs_op1_le P .ref D₀).trans hD) _
          _ ≤ ∑ ω, ‖((1 - liftEnv P k (TC.Dat k) GE) *ᵥ v) ω‖ ^ 2 := by
              rw [one_pow, one_mul]; exact normSq_braFO_mulVec_le P s _
          _ ≤ (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := normSq_one_sub_jointSector_ψ_le P LP S hCount π θ
      have hpart2 : ∑ ω', ‖(G *ᵥ ((1 - Rs_s s) *ᵥ z s)) ω'‖ ^ 2 ≤
          Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by
        refine (LAppRetainedAux.normSq_hermIdem_le hGh hGp _).trans ?_
        have hpush : (1 - Rs_s s) *ᵥ z s = (midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
            (braFO P k (TC.Dat k) s *ᵥ
              ((1 - liftEnv P k (TC.Dat k)
                (retCountLEEnv P k (TC.Dat k) ((slotSet P (!π)).filter (· < s)) mMax)) *ᵥ v)) := by
          simp only [z, Matrix.mulVec_mulVec]
          congr 1; rw [← Matrix.mul_assoc, ((Commute.one_left _).sub_left (hRs_D s)).eq,
            Matrix.mul_assoc]; congr 1
          have hsn : s ∉ (slotSet P (!π)).filter (· < s) := fun h => lt_irrefl s (Finset.mem_filter.mp h).2
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            braFO_mul_liftEnv_retCountLE P hsn mMax]
        rw [hpush]
        calc ∑ ω', ‖((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ _) ω'‖ ^ 2
            ≤ 1 ^ 2 * ∑ ω', ‖(braFO P k (TC.Dat k) s *ᵥ _) ω'‖ ^ 2 :=
              LAppRetainedAux.normSq_mul_le_of_norm_le _ zero_le_one
                ((norm_midRegs_op1_le P .ref D₀).trans hD) _
          _ ≤ ∑ ω, ‖((1 - liftEnv P k (TC.Dat k)
                (retCountLEEnv P k (TC.Dat k) ((slotSet P (!π)).filter (· < s)) mMax)) *ᵥ v) ω‖ ^ 2 := by
              rw [one_pow, one_mul]; exact normSq_braFO_mulVec_le P s _
          _ ≤ ∑ ω, ‖((1 - liftEnv P k (TC.Dat k) RE) *ᵥ v) ω‖ ^ 2 := by
              refine Finset.sum_le_sum fun ω _ => ?_
              have hle_cnt : (((slotSet P (!π)).filter (· < s)).filter
                  fun i => isSlotTagC P i (ω.2.2 i)).card ≤
                ((slotSet P (!π)).filter fun i => isSlotTagC P i (ω.2.2 i)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
              have hd : ∀ (S' : Finset (Fin P.L)),
                  ((1 - liftEnv P k (TC.Dat k) (retCountLEEnv P k (TC.Dat k) S' mMax)) *ᵥ v) ω =
                    if mMax < (S'.filter fun i => isSlotTagC P i (ω.2.2 i)).card then v ω else 0 := by
                intro S'
                have hM : (1 : CMatrix (PsiCfg P k (TC.Dat k))) -
                    liftEnv P k (TC.Dat k) (retCountLEEnv P k (TC.Dat k) S' mMax) =
                    Matrix.diagonal fun ω' : PsiCfg P k (TC.Dat k) =>
                      if mMax < (S'.filter fun i => isSlotTagC P i (ω'.2.2 i)).card then (1 : ℂ) else 0 := by
                  ext ω₁ ω₂
                  by_cases h : ω₁ = ω₂
                  · subst h
                    simp only [Matrix.sub_apply, Matrix.one_apply_eq, liftEnv, Matrix.of_apply,
                      true_and, if_true, retCountLEEnv, Matrix.diagonal_apply_eq]
                    by_cases hc : (S'.filter fun i => isSlotTagC P i (ω₁.2.2 i)).card ≤ mMax
                    · rw [if_pos hc, if_neg (not_lt.mpr hc), sub_self]
                    · rw [if_neg hc, if_pos (lt_of_not_ge hc), sub_zero]
                  · by_cases h1 : ω₁.1 = ω₂.1
                    · by_cases h2 : ω₁.2.1 = ω₂.2.1
                      · have h3 : ω₁.2.2 ≠ ω₂.2.2 := fun h3 => h (Prod.ext h1 (Prod.ext h2 h3))
                        simp [liftEnv, retCountLEEnv, h, h1, h2, h3]
                      · simp [liftEnv, retCountLEEnv, h, h2]
                    · simp [liftEnv, retCountLEEnv, h, h1]
                rw [hM, Matrix.mulVec_diagonal]; split_ifs <;> simp
              rw [hd, hd]
              split_ifs with h1 h2
              · rfl
              · exact absurd (lt_of_lt_of_le h1 hle_cnt) h2
              · rw [norm_zero, sq, mul_zero]; exact sq_nonneg _
              · rfl
          _ ≤ Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) :=
              normSq_one_sub_retCountLE_ψ_le P LP S hCount π θ
      linarith
    calc ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'', ‖(T s t *ᵥ ((1 - G * Rs_s s) *ᵥ z s)) ω''‖ ^ 2
        ≤ ∑ _s ∈ slotSet P (!π), 2 * ((slotSet P π).card : ℝ) *
            ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) :=
          Finset.sum_le_sum hper_s
      _ = 2 * (((slotSet P (!π)).card : ℝ) * ((slotSet P π).card : ℝ)) *
            ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (((2 : ℝ) ^ k) ^ 4 * ((2 : ℝ) ^ k) ^ 4) *
            ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (card_slotSet_le_pow4 P LP hCount (!π))
                (card_slotSet_le_pow4 P LP hCount π) (Nat.cast_nonneg _) (by positivity))
              (by norm_num))
            (by positivity)
      _ = 2 * ((2 : ℝ) ^ k) ^ 8 *
            ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) := by ring
  have hEq_goal : ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
            ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ
              ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                (braFO P k (TC.Dat k) s *ᵥ v))))) ω''‖ ^ 2 =
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(T s t *ᵥ z s) ω''‖ ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun ω'' _ => by simp only [T, z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hEq_goal]
  linarith

/-- Second term of `eq:splitweights` summed over `(s, t)` (`[L19]` on outward activation slices,
`[L8]`(5), `[L9]`). -/
theorem second_term_diff_le (hPB : PortBound) {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (S : TC.Sectors k D) (hCount : P.CountLE LP.mA LP.mB) (hlam : cs.lam ≤ 1 / 4) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
            ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
              (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
                ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                  (braFO P k (TC.Dat k) s *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)))))) ω''‖ ^ 2) ≤
      retErrSecond cs.lam cs.α k *
        Real.sqrt (∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2) +
      Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) +
      Real.sqrt (4 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  let x_op (s : Fin P.L) : CMatrix (MidCfg P k (TC.Dat k)) :=
    (midRegs P k (TC.Dat k)).op1 .out E₀ᵀ * RsMid P k (TC.Dat k) π cs.lam s *
      (midRegs P k (TC.Dat k)).op1 .ref D₀
  have hx_norm : ∀ s, ‖x_op s‖ ≤ 1 + cs.lam := fun s => by
    have hEt : ‖E₀ᵀ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E₀) fun x => ?_).trans hE
      have hconj := Matrix.l2_opNorm_mulVec E₀ᴴ (WithLp.toLp 2 (star x.ofLp))
      have hns : ‖WithLp.toLp 2 (star x.ofLp)‖ = ‖x‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp
      have hnv : ‖Matrix.toEuclideanLin E₀ᵀ x‖ =
          ‖Matrix.toEuclideanLin E₀ᴴ (WithLp.toLp 2 (star x.ofLp))‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvec : (E₀ᵀ *ᵥ x.ofLp) i = star ((E₀ᴴ *ᵥ star x.ofLp) i) := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply]
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hvec, norm_star]
      change ‖Matrix.toEuclideanLin E₀ᵀ x‖ ≤ ‖E₀‖ * ‖x‖
      rw [hnv]; exact hconj.trans (by rw [Matrix.l2_opNorm_conjTranspose, hns])
    calc ‖x_op s‖
        ≤ ‖(midRegs P k (TC.Dat k)).op1 .out E₀ᵀ‖ * ‖RsMid P k (TC.Dat k) π cs.lam s‖ *
            ‖(midRegs P k (TC.Dat k)).op1 .ref D₀‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * (1 + cs.lam) * 1 := by
          refine mul_le_mul (mul_le_mul ((norm_midRegs_op1_le P .out E₀ᵀ).trans hEt)
            (norm_RsMid_le P π cs.lam_pos.le s) (norm_nonneg _) zero_le_one)
            ((norm_midRegs_op1_le P .ref D₀).trans hD) (norm_nonneg _) (by have := cs.lam_pos; linarith)
      _ = 1 + cs.lam := by ring
  have h1lam_sq : (1 + cs.lam) ^ 2 ≤ 2 := by nlinarith [cs.lam_pos]
  have hx_comm_act : ∀ s act, Commute (outActProjMid P k (TC.Dat k) π act) (x_op s) := fun s act =>
    ((LAppRetainedAux.outActProjMid_commute_op1 P π act .out E₀ᵀ).mul_right
      (LAppRetainedAux.outActProjMid_commute_RsMid P π act cs.lam s)).mul_right
      (LAppRetainedAux.outActProjMid_commute_op1 P π act .ref D₀)
  have hx_comm_dyad : ∀ s {act} (hact : act ⊆ slotSet P π) p,
      Commute (dyadProjMid P k (TC.Dat k) act p) (x_op s) := fun s act hact p =>
    ((dyadProjMid_commute_op1_out P act p E₀ᵀ).mul_right
      (dyadProjMid_commute_RsMid P hact p cs.lam)).mul_right
      (dyadProjMid_commute_op1_ref P act p D₀)
  let y (s : Fin P.L) (act : Finset (Fin P.L)) : MidCfg P k (TC.Dat k) → ℂ :=
    outActProjMid P k (TC.Dat k) π act *ᵥ (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))
  have hslice_eq : ∀ s ∈ slotSet P (!π),
      ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
            (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 =
      ∑ act ∈ (slotSet P π).powerset, ∑ t ∈ act, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 := by
    intro s _
    have hsum_act : x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v) =
        ∑ act ∈ (slotSet P π).powerset, y s act := by
      funext ω'
      rw [Finset.sum_apply]
      have hterm : ∀ act, y s act ω' =
          if outActiveSet P π ω'.2.2 = act then (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω' else 0 :=
        fun act => by dsimp only [y]; rw [LAppRetainedAux.outActProjMid_eq_diag, Matrix.mulVec_diagonal]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single (outActiveSet P π ω'.2.2)
        (fun act _ hne => if_neg (Ne.symm hne))
        (fun hm => absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hm), if_pos rfl]
    conv_lhs => rw [hsum_act]
    calc ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
                ∑ act ∈ (slotSet P π).powerset, y s act)) ω''‖ ^ 2
        = ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ∑ act ∈ (slotSet P π).powerset,
              ‖(braPair P k (TC.Dat k) t *ᵥ
                ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ω'' _ => ?_
          have hlin : (braPair P k (TC.Dat k) t *ᵥ
                ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
                  ∑ act ∈ (slotSet P π).powerset, y s act)) ω'' =
              ∑ act ∈ (slotSet P π).powerset,
                (braPair P k (TC.Dat k) t *ᵥ
                  ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω'' := by
            simp only [Matrix.mulVec_sum, Finset.sum_apply]
          rw [hlin]
          have horth : ∀ act ∈ (slotSet P π).powerset,
              act ≠ insert t (outActiveSet P π ω''.2.2) →
              (braPair P k (TC.Dat k) t *ᵥ
                ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω'' = 0 := by
            intro act _ hne
            have hpush : (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act =
                outActProjMid P k (TC.Dat k) π act *ᵥ
                  ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
                    (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
              simp only [y, Matrix.mulVec_mulVec]
              congr 1
              rw [← Matrix.mul_assoc, ((Commute.one_right _).sub_right
                (LAppRetainedAux.outActProjMid_commute_KtMid (k := k) (κ := TC.Dat k) P π act (outTheta LP π) t)).symm.eq,
                Matrix.mul_assoc]
            rw [hpush]
            by_cases hta : t ∈ act
            · refine LAppRetainedAux.braPair_mul_outActProjMid_apply_ne P ht _ ω'' fun heq => hne ?_
              rw [heq, Finset.insert_erase hta]
            · rw [Matrix.mulVec_mulVec,
                LAppRetainedAux.braPair_mul_outActProjMid_of_notMem P ht hta, Matrix.zero_mulVec]
              rfl
          by_cases hm : insert t (outActiveSet P π ω''.2.2) ∈ (slotSet P π).powerset
          · rw [Finset.sum_eq_single _ (fun act ha hne => horth act ha hne) (fun h => absurd hm h),
              Finset.sum_eq_single _ (fun act ha hne => by rw [horth act ha hne, norm_zero, sq, mul_zero])
                (fun h => absurd hm h)]
          · rw [Finset.sum_eq_zero fun act ha => horth act ha (fun h => hm (h ▸ ha)),
              Finset.sum_eq_zero fun act ha => by
                rw [horth act ha (fun h => hm (h ▸ ha)), norm_zero, sq, mul_zero],
              norm_zero, sq, mul_zero]
      _ = ∑ act ∈ (slotSet P π).powerset, ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 := by
          calc _ = ∑ t ∈ slotSet P π, ∑ act ∈ (slotSet P π).powerset, ∑ ω'' : RestCfg P k (TC.Dat k),
                ‖(braPair P k (TC.Dat k) t *ᵥ
                  ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 :=
                Finset.sum_congr rfl fun t _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ act ∈ (slotSet P π).powerset, ∑ t ∈ act, ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 := by
          refine Finset.sum_congr rfl fun act hact => ?_
          refine (Finset.sum_subset (Finset.mem_powerset.mp hact) fun t ht hta => ?_).symm
          refine Finset.sum_eq_zero fun ω'' _ => ?_
          have hpush : (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act =
              outActProjMid P k (TC.Dat k) π act *ᵥ
                ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
                  (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
            simp only [y, Matrix.mulVec_mulVec]
            congr 1
            rw [← Matrix.mul_assoc, ((Commute.one_right _).sub_right
              (LAppRetainedAux.outActProjMid_commute_KtMid (k := k) (κ := TC.Dat k) P π act (outTheta LP π) t)).symm.eq,
              Matrix.mul_assoc]
          rw [hpush, Matrix.mulVec_mulVec,
            LAppRetainedAux.braPair_mul_outActProjMid_of_notMem P ht hta, Matrix.zero_mulVec]
          simp
  set smallActs := (slotSet P π).powerset.filter (fun act => act.card ≤ outActMax LP π)
  set bigActs := (slotSet P π).powerset.filter (fun act => outActMax LP π < act.card)
  have hpart : ∀ s ∈ slotSet P (!π),
      ∑ act ∈ (slotSet P π).powerset, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 =
      (∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2) +
      (∑ act ∈ bigActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2) := by
    intro s _
    exact (Finset.sum_filter_add_sum_filter_not _ (fun act => act.card ≤ outActMax LP π) _).symm.trans
      (by congr 2; ext act; simp [bigActs])
  have hLHS_rewrite :
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
            ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
              (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
                ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                  (braFO P k (TC.Dat k) s *ᵥ v)))))) ω''‖ ^ 2 =
      (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2) +
      (∑ s ∈ slotSet P (!π), ∑ act ∈ bigActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have heq1 : ∑ t ∈ slotSet P π, ∑ ω'',
          ‖(braPair P k (TC.Dat k) t *ᵥ
            ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
              ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
                (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
                  ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                    (braFO P k (TC.Dat k) s *ᵥ v)))))) ω''‖ ^ 2 =
        ∑ t ∈ slotSet P π, ∑ ω'',
          ‖(braPair P k (TC.Dat k) t *ᵥ
            ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
              (x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))) ω''‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω'' _ => ?_
      simp only [x_op, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq1, hslice_eq s hs, hpart s hs]
  rw [hLHS_rewrite]
  -- Bound the big-activation tail
  have hbig : ∑ s ∈ slotSet P (!π), ∑ act ∈ bigActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2 ≤
      2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by
    rw [Finset.sum_comm]
    calc ∑ act ∈ bigActs, ∑ s ∈ slotSet P (!π), ∑ t ∈ act, ∑ ω'',
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2
        ≤ ∑ act ∈ bigActs, ∑ s ∈ slotSet P (!π),
            (act.card : ℝ) * (2 * ∑ ω, ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖ ^ 2) := by
          refine Finset.sum_le_sum fun act hact => Finset.sum_le_sum fun s hs => ?_
          have hsn : s ∉ slotSet P π := fun h => ne_of_mem_slotSet_ne (by cases π <;> simp) hs h rfl
          calc ∑ t ∈ act, ∑ ω'',
                  ‖(braPair P k (TC.Dat k) t *ᵥ
                    ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2
              ≤ ∑ _t ∈ act, ∑ ω', ‖y s act ω'‖ ^ 2 := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hnb := LAppRetainedAux.normSq_mul_le_of_norm_le
                  (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) zero_le_one
                  (norm_one_sub_KtMid_le P π (outTheta_pos LP π).le t) (y s act)
                rw [one_pow, one_mul] at hnb
                exact (normSq_braPair_mulVec_le P t _).trans hnb
            _ = (act.card : ℝ) * ∑ ω', ‖y s act ω'‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (act.card : ℝ) * (2 * ∑ ω, ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖ ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have hpush : y s act = x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ
                    (outActProjPsi P k (TC.Dat k) π act *ᵥ v)) := by
                  simp only [y, Matrix.mulVec_mulVec]
                  congr 1; rw [← Matrix.mul_assoc, (hx_comm_act s act).eq, Matrix.mul_assoc,
                    LAppRetainedAux.braFO_mul_outActProjPsi P π act hsn]
                rw [hpush]
                exact (LAppRetainedAux.normSq_mul_le_of_norm_le (x_op s) (by have := cs.lam_pos; linarith)
                  (hx_norm s) _).trans (by
                    nlinarith [normSq_braFO_mulVec_le P s (outActProjPsi P k (TC.Dat k) π act *ᵥ v),
                      Finset.sum_nonneg (s := Finset.univ) fun ω _ =>
                        sq_nonneg ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖])
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 8 *
            ∑ act ∈ bigActs, ∑ ω, ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun act hact => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1))).trans
              (card_slotSet_le_pow4 P LP hCount π)
          have h2 : ((slotSet P (!π)).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
            card_slotSet_le_pow4 P LP hCount (!π)
          have hnn : 0 ≤ ∑ ω, ‖(outActProjPsi P k (TC.Dat k) π act *ᵥ v) ω‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hprod : ((slotSet P (!π)).card : ℝ) * (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 8 := by
            calc ((slotSet P (!π)).card : ℝ) * (act.card : ℝ)
                ≤ ((2 : ℝ) ^ k) ^ 4 * ((2 : ℝ) ^ k) ^ 4 :=
                  mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
              _ = ((2 : ℝ) ^ k) ^ 8 := by ring
          nlinarith
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(outLen LP π * (4 : ℝ) ^ k / 3)) :=
          mul_le_mul_of_nonneg_left (sum_normSq_outActProj_gt_ψ_le P LP S hCount π θ) (by positivity)
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hδy : cs.δ ≤ outLen LP π := cs.δ_le_one.trans (one_le_outLen LP π)
          have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
          nlinarith
  -- Split small activations by dyadProjMid
  let D_m (act : Finset (Fin P.L)) := dyadProjMid P k (TC.Dat k) act (Nat.clog 2 act.card)
  have hsmall_split :
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2) ≤
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2) +
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ ((1 - D_m act) *ᵥ y s act))) ω''‖ ^ 2) := by
    let idx : Type := Fin P.L × Finset (Fin P.L) × Fin P.L × RestCfg P k (TC.Dat k)
    let f₁ : idx → ℂ := fun q =>
      if q.1 ∈ slotSet P (!π) ∧ q.2.1 ∈ smallActs ∧ q.2.2.1 ∈ q.2.1 then
        (braPair P k (TC.Dat k) q.2.2.1 *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) q.2.2.1) *ᵥ
            (D_m q.2.1 *ᵥ y q.1 q.2.1))) q.2.2.2
      else 0
    let f₂ : idx → ℂ := fun q =>
      if q.1 ∈ slotSet P (!π) ∧ q.2.1 ∈ smallActs ∧ q.2.2.1 ∈ q.2.1 then
        (braPair P k (TC.Dat k) q.2.2.1 *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) q.2.2.1) *ᵥ
            ((1 - D_m q.2.1) *ᵥ y q.1 q.2.1))) q.2.2.2
      else 0
    have hsum_eq : ∀ (g : Fin P.L → Finset (Fin P.L) → Fin P.L → RestCfg P k (TC.Dat k) → ℂ),
        ∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'', ‖g s act t ω''‖ ^ 2 =
          ∑ q : idx, ‖if q.1 ∈ slotSet P (!π) ∧ q.2.1 ∈ smallActs ∧ q.2.2.1 ∈ q.2.1 then
            g q.1 q.2.1 q.2.2.1 q.2.2.2 else 0‖ ^ 2 := fun g => by
      dsimp only [idx]
      rw [Fintype.sum_prod_type]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (slotSet P (!π))) fun s _ hs =>
        Finset.sum_eq_zero fun _ _ => by simp [show ¬ s ∈ slotSet P (!π) from fun h => hs h]]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Fintype.sum_prod_type,
        ← Finset.sum_subset (Finset.subset_univ smallActs) fun act _ hact =>
          Finset.sum_eq_zero fun _ _ => by simp [show ¬ act ∈ smallActs from fun h => hact h]]
      refine Finset.sum_congr rfl fun act hact => ?_
      rw [Fintype.sum_prod_type,
        ← Finset.sum_subset (Finset.subset_univ act) fun t _ ht =>
          Finset.sum_eq_zero fun _ _ => by simp [show ¬ t ∈ act from fun h => ht h]]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ω'' _ => ?_
      simp [hs, hact, ht]
    rw [hsum_eq (fun s act t ω'' => (braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''),
      hsum_eq (fun s act t ω'' => (braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''),
      hsum_eq (fun s act t ω'' => (braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ ((1 - D_m act) *ᵥ y s act))) ω'')]
    have hadd : ∀ q : idx,
        (if q.1 ∈ slotSet P (!π) ∧ q.2.1 ∈ smallActs ∧ q.2.2.1 ∈ q.2.1 then
          (braPair P k (TC.Dat k) q.2.2.1 *ᵥ
            ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) q.2.2.1) *ᵥ y q.1 q.2.1)) q.2.2.2
         else 0) = f₁ q + f₂ q := fun q => by
      dsimp only [f₁, f₂]
      split_ifs with h
      · have : y q.1 q.2.1 = D_m q.2.1 *ᵥ y q.1 q.2.1 + (1 - D_m q.2.1) *ᵥ y q.1 q.2.1 := by
          rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
        conv_lhs => rw [this, Matrix.mulVec_add, Matrix.mulVec_add]
        rfl
      · simp
    simp_rw [hadd]
    exact LAppRetainedAux.normSq_sqrt_add_le f₁ f₂
  have htyp : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2) ≤
      retErrSecond cs.lam cs.α k *
        Real.sqrt (∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2) := by
    have hper : ∀ s ∈ slotSet P (!π), ∀ act ∈ smallActs,
        ∑ t ∈ act, ∑ ω'',
          ‖(braPair P k (TC.Dat k) t *ᵥ
            ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2 ≤
        (retErrSecond cs.lam cs.α k) ^ 2 *
          ∑ ω', ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2 := by
      intro s _ act hact
      have hact_sub : act ⊆ slotSet P π := Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1
      have hact_le : act.card ≤ outActMax LP π := (Finset.mem_filter.mp hact).2
      have hact_real : (act.card : ℝ) ≤ 2 * outLen LP π * (4 : ℝ) ^ k :=
        (Nat.cast_le.mpr hact_le).trans (Nat.floor_le (by have := outLen_pos LP π; positivity))
      have hact_cube : act.card ≤ (2 ^ k) ^ 3 := by
        have hyc : outLen LP π ≤ LP.c := by cases π <;> simp [outLen, LP.β_le_c]
        have hN : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have : (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 3 := by
          have := LP.c_le; have := cs.α_le_one; rw [hN] at hact_real
          have h2y : 2 * outLen LP π ≤ (2 : ℝ) ^ k := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
          calc (act.card : ℝ) ≤ 2 * outLen LP π * ((2 : ℝ) ^ k) ^ 2 := hact_real
            _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 := mul_le_mul_of_nonneg_right h2y (sq_nonneg _)
            _ = ((2 : ℝ) ^ k) ^ 3 := by ring
        exact_mod_cast this
      have hSp : act.card ≤ 2 ^ Nat.clog 2 act.card := Nat.le_pow_clog (by norm_num) _
      have hp_le_2act : 2 ^ Nat.clog 2 act.card ≤ 2 * max 1 act.card := by
        rcases Nat.eq_zero_or_pos act.card with h0 | hp
        · rw [h0]; simp
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with h1 | h2
          · rw [← h1]; simp
          · have hcl := Nat.clog_pos (by norm_num : 1 < 2) h2
            have hprev : 2 ^ (Nat.clog 2 act.card - 1) < act.card := by
              by_contra hge
              have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (not_lt.mp hge)
              omega
            have : 2 ^ Nat.clog 2 act.card = 2 * 2 ^ (Nat.clog 2 act.card - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hcl]
            omega
      have hpM : 2 ^ Nat.clog 2 act.card ≤ 2 * (2 ^ k) ^ 3 := by
        have hn1 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow 3 (2 ^ k) (by have := Nat.one_le_two_pow (n := k); omega)
        omega
      have hpy : ((2 ^ Nat.clog 2 act.card : ℕ) : ℝ) ≤ 4 * outLen LP π * (4 : ℝ) ^ k := by
        have h1 : ((2 ^ Nat.clog 2 act.card : ℕ) : ℝ) ≤ 2 * max 1 (act.card : ℝ) := by
          exact_mod_cast hp_le_2act
        have h4 : (1 : ℝ) ≤ outLen LP π * (4 : ℝ) ^ k :=
          one_le_mul_of_one_le_of_one_le (one_le_outLen LP π) (one_le_pow₀ (by norm_num))
        rcases le_total (1 : ℝ) (act.card : ℝ) with h | h
        · rw [max_eq_right h] at h1; linarith
        · rw [max_eq_left h] at h1; linarith
      have hrep : ∀ t ∈ act,
          (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act) =
          (1 - weightK (midRegs P k (TC.Dat k)) (tagPProjMid P k (TC.Dat k)) act
              (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act) := by
        intro t _
        have hpull : D_m act *ᵥ y s act = outActProjMid P k (TC.Dat k) π act *ᵥ (D_m act *ᵥ y s act) := by
          simp only [y, Matrix.mulVec_mulVec]
          refine congrArg (· *ᵥ v) ?_
          rw [← Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act) (D_m act),
            (dyadProjMid_commute_outActProjMid P act _ π act).symm.eq,
            Matrix.mul_assoc (D_m act),
            ← Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act) (outActProjMid P k (TC.Dat k) π act),
            LAppRetainedAux.outActProjMid_mul_self P π act]
        have hmat : (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *
              outActProjMid P k (TC.Dat k) π act =
            (1 - weightK (midRegs P k (TC.Dat k)) (tagPProjMid P k (TC.Dat k)) act
              (outTheta LP π) t) * outActProjMid P k (TC.Dat k) π act := by
          have hK1 : Commute (outActProjMid P k (TC.Dat k) π act)
              (KtMid P k (TC.Dat k) π (outTheta LP π) t) :=
            LAppRetainedAux.outActProjMid_commute_KtMid P π act (outTheta LP π) t
          have hK2 : Commute (outActProjMid P k (TC.Dat k) π act)
              (weightK (midRegs P k (TC.Dat k)) (tagPProjMid P k (TC.Dat k)) act
                (outTheta LP π) t) := by
            rw [weightK]
            exact commute_nonsing_inv ((Commute.one_right _).add_right
              ((Commute.sum_right _ _ _ fun j _ =>
                ((by rw [LAppRetainedAux.tagPProjMid_eq_diag]; exact LAppRetainedAux.outActProjMid_commute_diag P π act _) :
                  Commute (outActProjMid P k (TC.Dat k) π act) (tagPProjMid P k (TC.Dat k) j)).mul_right
                (commute_bellAt_of_commute_op1 (midRegs P k (TC.Dat k))
                  (fun a M => LAppRetainedAux.outActProjMid_commute_op1 P π act a M)
                  (by intro h; cases h))).smul_right _))
          rw [((Commute.one_right _).sub_right hK1).symm.eq,
            ((Commute.one_right _).sub_right hK2).symm.eq,
            Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
            LAppRetainedAux.outActProjMid_mul_KtMid_eq_weightK_of_nonneg P hact_sub (outTheta_pos LP π).le t]
        conv_lhs => rw [hpull, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, ← hpull]
      have hLHS_eq : ∑ t ∈ act, ∑ ω'',
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2 =
          ∑ t ∈ act, ∑ ω'',
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - weightK (midRegs P k (TC.Dat k)) (tagPProjMid P k (TC.Dat k)) act
                  (cs.lam / outLen LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ω'' _ => ?_
        rw [hrep t ht]; rfl
      rw [hLHS_eq]
      have hdyad := sum_normSq_braPair_one_sub_K_le P hPB act LP.one_le_k hSp hpM cs.lam_pos hlam
        (one_le_outLen LP π) hact_real hpy (D_m act *ᵥ y s act) fun j hj r hr => by
          rw [Matrix.mulVec_mulVec, dyadProjMid_mul_sectorProj P act hj hr]
      have hfac := dyadic_factor_le LP π
      have hx_le : Real.sqrt (∑ ω', ‖(D_m act *ᵥ y s act) ω'‖ ^ 2) ≤
          (1 + cs.lam) * Real.sqrt (∑ ω',
            ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2) := by
        have hpush : D_m act *ᵥ y s act = D_m act *ᵥ (x_op s *ᵥ
            (outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))) := by
          simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          refine congrArg (· *ᵥ v) ?_
          rw [← Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act),
            (hx_comm_act s act).eq, Matrix.mul_assoc]
        rw [hpush]
        refine Real.sqrt_le_iff.mpr ⟨by have := cs.lam_pos; positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact (LAppRetainedAux.normSq_hermIdem_le (dyadProjMid_isHermitian P act _)
          (dyadProjMid_mul_self P act _) _).trans
          (LAppRetainedAux.normSq_mul_le_of_norm_le (x_op s) (by have := cs.lam_pos; linarith)
            (hx_norm s) _)
      have hcomb : Real.sqrt (∑ t ∈ act, ∑ ω'',
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - weightK (midRegs P k (TC.Dat k)) (tagPProjMid P k (TC.Dat k)) act
                  (cs.lam / outLen LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2) ≤
          retErrSecond cs.lam cs.α k *
            Real.sqrt (∑ ω', ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2) := by
        refine hdyad.trans ?_
        have hCd_nn : 0 ≤ Real.sqrt Cd * CdSum *
            (Real.sqrt cs.lam + Real.sqrt (cs.lam / outLen LP π) *
              Real.log (2 * outLen LP π ^ 2 / cs.lam) +
              (outLen LP π / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) +
              ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k)) := by
          have hlog : 0 ≤ Real.log (2 * outLen LP π ^ 2 / cs.lam) :=
            Real.log_nonneg ((one_le_div cs.lam_pos).mpr (by
              have := one_le_outLen LP π; have := cs.lam_le_one; nlinarith))
          have hlogn : 0 ≤ Real.log ((2 : ℝ) ^ k) :=
            Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          have := Cd_pos.le; have := CdSum_pos.le; have := cs.lam_pos.le; have := outLen_pos LP π
          positivity
        calc _ ≤ _ * ((1 + cs.lam) * Real.sqrt (∑ ω',
                  ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hx_le hCd_nn
          _ = ((1 + cs.lam) * _) * Real.sqrt _ := by ring
          _ ≤ retErrSecond cs.lam cs.α k * Real.sqrt _ :=
              mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      exact hsq
    have hsum : ∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
          ‖(braPair P k (TC.Dat k) t *ᵥ
            ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ (D_m act *ᵥ y s act))) ω''‖ ^ 2 ≤
        (retErrSecond cs.lam cs.α k) ^ 2 *
          ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
            ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 := by
      calc _ ≤ ∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, (retErrSecond cs.lam cs.α k) ^ 2 *
                ∑ ω', ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2 :=
            Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun act ha => hper s hs act ha
        _ = (retErrSecond cs.lam cs.α k) ^ 2 *
              ∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs,
                ∑ ω', ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (retErrSecond cs.lam cs.α k) ^ 2 *
              ∑ s ∈ slotSet P (!π), ∑ ω', ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (sq_nonneg _)
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun ω' _ => ?_
            have hd : ∀ act, ‖(outActProjMid P k (TC.Dat k) π act *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)) ω'‖ ^ 2 =
                if outActiveSet P π ω'.2.2 = act then ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2 else 0 := fun act => by
              rw [LAppRetainedAux.outActProjMid_eq_diag, Matrix.mulVec_diagonal]; split_ifs <;> simp
            simp_rw [hd]
            rw [Finset.sum_ite_eq]
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
    have hpos : 0 ≤ retErrSecond cs.lam cs.α k := by
      unfold retErrSecond
      have hlog : 0 ≤ Real.log (2 / cs.lam) :=
        Real.log_nonneg ((one_le_div cs.lam_pos).mpr (by linarith [cs.lam_le_one]))
      have hlogn : 0 ≤ Real.log ((2 : ℝ) ^ k) :=
        Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have := Cd_pos.le; have := CdSum_pos.le; have := cs.lam_pos.le; have := cs.α_pos.le
      positivity
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
  have hatyp : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
        ‖(braPair P k (TC.Dat k) t *ᵥ
          ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ ((1 - D_m act) *ᵥ y s act))) ω''‖ ^ 2) ≤
      Real.sqrt (4 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_comm]
    calc ∑ act ∈ smallActs, ∑ s ∈ slotSet P (!π), ∑ t ∈ act, ∑ ω'',
            ‖(braPair P k (TC.Dat k) t *ᵥ
              ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ ((1 - D_m act) *ᵥ y s act))) ω''‖ ^ 2
        ≤ ∑ act ∈ smallActs, ∑ s ∈ slotSet P (!π),
            (act.card : ℝ) * (2 * ∑ ω,
              ‖((1 - liftEnv P k (TC.Dat k)
                (dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card))) *ᵥ
                (outActProjPsi P k (TC.Dat k) π act *ᵥ v)) ω‖ ^ 2) := by
          refine Finset.sum_le_sum fun act hact => Finset.sum_le_sum fun s hs => ?_
          have hact_sub : act ⊆ slotSet P π := Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1
          have hsn : s ∉ slotSet P π := fun h => ne_of_mem_slotSet_ne (by cases π <;> simp) hs h rfl
          have hsn_act : s ∉ act := fun h => hsn (hact_sub h)
          set DE : CMatrix (LowEnv P k (TC.Dat k)) := dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card)
          set w_s : PsiCfg P k (TC.Dat k) → ℂ :=
            (1 - liftEnv P k (TC.Dat k) DE) *ᵥ (outActProjPsi P k (TC.Dat k) π act *ᵥ v)
          calc ∑ t ∈ act, ∑ ω'',
                  ‖(braPair P k (TC.Dat k) t *ᵥ
                    ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ ((1 - D_m act) *ᵥ y s act))) ω''‖ ^ 2
              ≤ ∑ _t ∈ act, ∑ ω', ‖((1 - D_m act) *ᵥ y s act) ω'‖ ^ 2 := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hnb := LAppRetainedAux.normSq_mul_le_of_norm_le
                  (1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) zero_le_one
                  (norm_one_sub_KtMid_le P π (outTheta_pos LP π).le t) ((1 - D_m act) *ᵥ y s act)
                rw [one_pow, one_mul] at hnb
                exact (normSq_braPair_mulVec_le P t _).trans hnb
            _ = (act.card : ℝ) * ∑ ω', ‖((1 - D_m act) *ᵥ y s act) ω'‖ ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (act.card : ℝ) * (2 * ∑ ω, ‖w_s ω‖ ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have hpush : (1 - D_m act) *ᵥ y s act = x_op s *ᵥ (braFO P k (TC.Dat k) s *ᵥ w_s) := by
                  simp only [y, w_s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
                  refine congrArg (· *ᵥ v) ?_
                  rw [← Matrix.mul_assoc (1 - D_m act),
                    ((Commute.one_left _).sub_left (dyadProjMid_commute_outActProjMid P act _ π act)).eq,
                    Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act),
                    ← Matrix.mul_assoc (1 - D_m act),
                    ((Commute.one_left _).sub_left (hx_comm_dyad s hact_sub _)).eq,
                    Matrix.mul_assoc (x_op s),
                    ← Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act),
                    (hx_comm_act s act).eq,
                    Matrix.mul_assoc (x_op s),
                    ← Matrix.mul_assoc (outActProjMid P k (TC.Dat k) π act),
                    ((Commute.one_right _).sub_right (dyadProjMid_commute_outActProjMid P act _ π act).symm).eq,
                    Matrix.mul_assoc (1 - D_m act)]
                  have hb : (1 - D_m act) * (outActProjMid P k (TC.Dat k) π act * braFO P k (TC.Dat k) s) =
                      braFO P k (TC.Dat k) s *
                        ((1 - liftEnv P k (TC.Dat k) DE) * outActProjPsi P k (TC.Dat k) π act) := by
                    rw [← LAppRetainedAux.braFO_mul_outActProjPsi P π act hsn,
                      ← Matrix.mul_assoc (1 - D_m act),
                      ← Matrix.mul_assoc (braFO P k (TC.Dat k) s),
                      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
                      braFO_mul_liftEnv_dyadProj P hsn_act]
                  rw [hb]
                rw [hpush]
                have h1 := LAppRetainedAux.normSq_mul_le_of_norm_le (x_op s)
                  (by have := cs.lam_pos; linarith) (hx_norm s) (braFO P k (TC.Dat k) s *ᵥ w_s)
                have h2 := normSq_braFO_mulVec_le P s w_s
                have h3 : 0 ≤ ∑ ω, ‖w_s ω‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                nlinarith
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 8 *
            ∑ act ∈ smallActs, ∑ ω,
              ‖((1 - liftEnv P k (TC.Dat k)
                (dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card))) *ᵥ
                (outActProjPsi P k (TC.Dat k) π act *ᵥ v)) ω‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun act hact => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hact).1))).trans
              (card_slotSet_le_pow4 P LP hCount π)
          have h2 : ((slotSet P (!π)).card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 4 :=
            card_slotSet_le_pow4 P LP hCount (!π)
          have hnn : 0 ≤ ∑ ω, ‖((1 - liftEnv P k (TC.Dat k)
              (dyadProjEnv P k (TC.Dat k) act (Nat.clog 2 act.card))) *ᵥ
              (outActProjPsi P k (TC.Dat k) π act *ᵥ v)) ω‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hprod : ((slotSet P (!π)).card : ℝ) * (act.card : ℝ) ≤ ((2 : ℝ) ^ k) ^ 8 := by
            calc ((slotSet P (!π)).card : ℝ) * (act.card : ℝ)
                ≤ ((2 : ℝ) ^ k) ^ 4 * ((2 : ℝ) ^ k) ^ 4 :=
                  mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
              _ = ((2 : ℝ) ^ k) ^ 8 := by ring
          nlinarith
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 8 * (2 * ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) :=
          mul_le_mul_of_nonneg_left (sum_normSq_dyadProj_tail_ψ_le P LP S hCount π θ) (by positivity)
      _ = 4 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) := by ring
  have h1 := LAppRetainedAux.sqrt_add_le_add_sqrt
    (a := ∑ s ∈ slotSet P (!π), ∑ act ∈ smallActs, ∑ t ∈ act, ∑ ω'',
      ‖(braPair P k (TC.Dat k) t *ᵥ
        ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2)
    (b := ∑ s ∈ slotSet P (!π), ∑ act ∈ bigActs, ∑ t ∈ act, ∑ ω'',
      ‖(braPair P k (TC.Dat k) t *ᵥ
        ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ y s act)) ω''‖ ^ 2)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbig_sq := Real.sqrt_le_sqrt hbig
  linarith

end SplitBounds

/-! ### Main retained-weight theorems (`[L20]`, `eq:retained`) -/

section Main

/-- Pointwise comparison between the unweighted ordered norm `[L12]` and the weighted expectation
`⟨Q_s B_t E_{st}⟩_{ψ_π}` (`[L20]`(3)). -/
theorem retained_pointwise_le {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB) (hlam : cs.lam ≤ 1 / 4) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) {D₀ E₀ : CMatrix (TC.Dat k)}
    (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1) :
    Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω''‖ ^ 2
        else 0) ≤
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) D₀ t *
              Est P k (TC.Dat k) π cs.lam E₀ s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) +
      retErr cs.lam cs.α k *
        Real.sqrt (∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
          ‖(braFO P k (TC.Dat k) s *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω'‖ ^ 2) +
      retTail cs.δ k := by
  set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
  let Wvec (s t : Fin P.L) := weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam D₀ E₀ s t *ᵥ v
  let T1 (s t : Fin P.L) := braPair P k (TC.Dat k) t *ᵥ
    ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
      ((1 - RsMid P k (TC.Dat k) π cs.lam s) *ᵥ
        ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ (braFO P k (TC.Dat k) s *ᵥ v))))
  let T2 (s t : Fin P.L) := braPair P k (TC.Dat k) t *ᵥ
    ((1 - KtMid P k (TC.Dat k) π (outTheta LP π) t) *ᵥ
      ((midRegs P k (TC.Dat k)).op1 .out E₀ᵀ *ᵥ
        (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
          ((midRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ (braFO P k (TC.Dat k) s *ᵥ v)))))
  let idx := {s : Fin P.L // s ∈ slotSet P (!π)} × {t : Fin P.L // t ∈ slotSet P π} ×
    RestCfg P k (TC.Dat k)
  let fw : idx → ℂ := fun q => if q.1.1 < q.2.1.1 then Wvec q.1.1 q.2.1.1 q.2.2 else 0
  let f1 : idx → ℂ := fun q => if q.1.1 < q.2.1.1 then T1 q.1.1 q.2.1.1 q.2.2 else 0
  let f2 : idx → ℂ := fun q => if q.1.1 < q.2.1.1 then T2 q.1.1 q.2.1.1 q.2.2 else 0
  have hU_eq : ∀ s ∈ slotSet P (!π), ∀ t ∈ slotSet P π, ∀ ω'',
      (Γ P k (TC.Dat k) s t *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω'' =
      Wvec s t ω'' + (T1 s t ω'' + T2 s t ω'') := by
    intro s hs t ht ω''
    have hsp := unweighted_sub_weighted_eq P (κ := TC.Dat k) (outTheta_pos LP π).le cs.lam_pos.le D₀ E₀ hs ht
    have hv := congrFun (congrArg (fun M => M *ᵥ v) hsp) ω''
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply,
      Pi.add_apply] at hv
    have hv' : (Γ P k (TC.Dat k) s t *ᵥ ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
        ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω'' - Wvec s t ω'' =
        T1 s t ω'' + T2 s t ω'' := by
      simpa only [Wvec, T1, T2, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hv
    exact eq_add_of_sub_eq' hv'
  have hmink : Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω''‖ ^ 2
        else 0) ≤
      Real.sqrt (∑ q : idx, ‖fw q‖ ^ 2) +
      Real.sqrt (∑ q : idx, ‖f1 q‖ ^ 2) +
      Real.sqrt (∑ q : idx, ‖f2 q‖ ^ 2) := by
    have hLHS : (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω''‖ ^ 2
        else 0) = ∑ q : idx, ‖fw q + (f1 q + f2 q)‖ ^ 2 := by
      symm
      dsimp only [idx]
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans
        (Finset.sum_coe_sort (slotSet P (!π)) (fun s =>
          ∑ t ∈ slotSet P π, if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(Γ P k (TC.Dat k) s t *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω''‖ ^ 2 else 0))
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun t _ => ?_).trans
        (Finset.sum_coe_sort (slotSet P π) (fun t =>
          if s.1 < t then ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(Γ P k (TC.Dat k) s.1 t *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 .ref D₀ *ᵥ
                ((psiRegs P k (TC.Dat k)).op1 (Oreg t) E₀ *ᵥ v))) ω''‖ ^ 2 else 0))
      by_cases hlt : s.1 < t.1
      · simp only [hlt, ↓reduceIte, fw, f1, f2]
        exact Finset.sum_congr rfl fun ω'' _ => by rw [hU_eq s.1 s.2 t.1 t.2 ω'']
      · simp [hlt, fw, f1, f2]
    rw [hLHS]
    linarith [LAppRetainedAux.normSq_sqrt_add_le fw (fun q => f1 q + f2 q),
      LAppRetainedAux.normSq_sqrt_add_le f1 f2]
  have hW_eq : ∑ q : idx, ‖fw q‖ ^ 2 =
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star v ⬝ᵥ
            ((Qs P k (TC.Dat k) s * Bt P k (TC.Dat k) π (outTheta LP π) D₀ t *
              Est P k (TC.Dat k) π cs.lam E₀ s t) *ᵥ v)).re
        else 0 := by
    dsimp only [idx]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (Finset.sum_coe_sort (slotSet P (!π)) (fun s =>
        ∑ t ∈ slotSet P π, if s < t then
          (star v ⬝ᵥ
            ((Qs P k (TC.Dat k) s * Bt P k (TC.Dat k) π (outTheta LP π) D₀ t *
              Est P k (TC.Dat k) π cs.lam E₀ s t) *ᵥ v)).re else 0))
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans
      (Finset.sum_coe_sort (slotSet P π) (fun t =>
        if s.1 < t then
          (star v ⬝ᵥ
            ((Qs P k (TC.Dat k) s.1 * Bt P k (TC.Dat k) π (outTheta LP π) D₀ t *
              Est P k (TC.Dat k) π cs.lam E₀ s.1 t) *ᵥ v)).re else 0))
    by_cases hlt : s.1 < t.1
    · simp only [hlt, ↓reduceIte, fw]
      exact weighted_vector_normSq P (outTheta_pos LP π).le cs.lam_pos.le D₀ E₀ s.2 t.2 v
    · simp [hlt, fw]
  have h1_le : Real.sqrt (∑ q : idx, ‖f1 q‖ ^ 2) ≤
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'', ‖T1 s t ω''‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    dsimp only [idx]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun s _ => ?_).trans_eq
      (Finset.sum_coe_sort (slotSet P (!π))
        (fun s => ∑ t ∈ slotSet P π, ∑ ω'', ‖T1 s t ω''‖ ^ 2))
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun t _ => ?_).trans_eq
      (Finset.sum_coe_sort (slotSet P π) (fun t => ∑ ω'', ‖T1 s.1 t ω''‖ ^ 2))
    refine Finset.sum_le_sum fun ω'' _ => ?_
    simp only [f1]; split_ifs; exact le_rfl; simp [sq_nonneg]
  have h2_le : Real.sqrt (∑ q : idx, ‖f2 q‖ ^ 2) ≤
      Real.sqrt (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π, ∑ ω'', ‖T2 s t ω''‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    dsimp only [idx]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun s _ => ?_).trans_eq
      (Finset.sum_coe_sort (slotSet P (!π))
        (fun s => ∑ t ∈ slotSet P π, ∑ ω'', ‖T2 s t ω''‖ ^ 2))
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun t _ => ?_).trans_eq
      (Finset.sum_coe_sort (slotSet P π) (fun t => ∑ ω'', ‖T2 s.1 t ω''‖ ^ 2))
    refine Finset.sum_le_sum fun ω'' _ => ?_
    simp only [f2]; split_ifs; exact le_rfl; simp [sq_nonneg]
  have hf1 := first_term_diff_le P hPB LP S hCount π θ hD hE
  have hf2 := second_term_diff_le P hPB LP S hCount hlam π θ hD hE
  have htail_le :
      Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 *
        ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))) +
      Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) +
      Real.sqrt (4 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) ≤
      retTail cs.δ k := by
    set A := ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)
    set B := ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have h8_11 : ((2 : ℝ) ^ k) ^ 8 ≤ ((2 : ℝ) ^ k) ^ 11 :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
    have h1 : Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 *
          ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3)))) ≤
        Real.sqrt 2 * Real.sqrt A + Real.sqrt 2 * Real.sqrt B := by
      have : 2 * ((2 : ℝ) ^ k) ^ 8 *
          ((1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) + Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) ≤
          2 * A + 2 * B := by
        have h1' : ((2 : ℝ) ^ k) ^ 8 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1) ≤ A :=
          mul_le_mul_of_nonneg_right h8_11 (by positivity)
        linarith
      refine (Real.sqrt_le_sqrt this).trans ?_
      refine (LAppRetainedAux.sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt (2 * ((2 : ℝ) ^ k) ^ 8 * Real.exp (-(cs.δ * (4 : ℝ) ^ k / 3))) =
        Real.sqrt 2 * Real.sqrt B := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : Real.sqrt (4 * ((2 : ℝ) ^ k) ^ 11 * (1 / 2 : ℝ) ^ (32 * 2 ^ k + 1)) =
        2 * Real.sqrt A := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs2_le2 : Real.sqrt 2 ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2s2_le3 : 2 * Real.sqrt 2 ≤ 3 := by
      have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    unfold retTail
    rw [h2, h3]
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  rw [hW_eq] at hmink
  unfold retErr
  linarith

/-- **Plan `retained`** (`[L20]`, `eq:retained`): for `4 C_s⁴ γ² ≤ 1/64`, `lam ≤ retLamMax`,
`α ≤ retAlphaMax`, `nRet cs ≤ 2^k` and `ε ≤ c0Ord * LP.score` on the regime-1 family, there is an
order `π` and `(D_op, E_op) ∈ {(D_Y, 1), (D_X, D_Z)}` (the exact witness of `ordered_mass`) with
`c₃ * π_{last(π)} ≤ 𝔼 ∑_{s < t} ⟨Q_s B_t E_{st}⟩_{ψ_π}`. -/
theorem retained {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nRet cs ≤ 2 ^ k) {ε : ℝ}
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
      c3Ret * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
              ((Qs P k (TC.Dat k) s *
                Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
                Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
           else 0) ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hord⟩ :=
    ordered_mass P hPB LP S hCount hγ ((nOrd_le_nRet cs).trans hn) hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  have hD_norm : ∀ θ, ‖D_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact TC.norm_defect_le _
  have hE_norm : ∀ θ, ‖E_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact TC.norm_one_le
    · exact TC.norm_defect_le _
  have hD_cont : Continuous D_op := by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact TC.continuous_defect.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    · exact TC.continuous_defect.comp (continuous_fst.comp continuous_fst)
  have hE_cont : Continuous E_op := by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact continuous_const
    · exact TC.continuous_defect.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hε_le : ε ≤ LP.pi (if π then LP.β else LP.c) := by
    have hsc_pos : 0 < LP.score := by
      rw [TC.LowParams.score]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
        (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
    have hmin := (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
    cases π
    · exact hmin.trans (min_le_right _ _)
    · exact hmin.trans (min_le_left _ _)
  have hpi_lb : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
    LP.δ_div_N_le_pi (by cases π <;> simp)
  have hpt : ∀ θ : LC.Theta1 k (TC.Dat k),
      (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω''‖ ^ 2
        else 0) ≤
      2 * (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) +
      (c2Ord / 2) * LP.pi (if π then LP.β else LP.c) := by
    intro θ
    set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    set U_sq := ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
      if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ v))) ω''‖ ^ 2
      else 0
    set W_sq := ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
      if s < t then
        (star v ⬝ᵥ
          ((Qs P k (TC.Dat k) s *
            Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
            Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ v)).re
      else 0
    set R_sq := ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
      ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2
    have hU0 : 0 ≤ U_sq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl
    have hW0 : 0 ≤ W_sq := Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t ht => by
      split_ifs
      · rw [← weighted_vector_normSq P (outTheta_pos LP π).le cs.lam_pos.le (D_op θ) (E_op θ) hs ht v]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    have hR0 : 0 ≤ R_sq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle := retained_pointwise_le P hPB LP S hCount (hlam.trans retLamMax_le_quarter) π θ
      (hD_norm θ) (hE_norm θ)
    have hR_le : R_sq ≤ 133 * LP.pi (if π then LP.β else LP.c) :=
      sum_normSq_braFO_le_pi P hPB LP S hCount ((nOrd_le_nRet cs).trans hn) π θ (hε θ) hε_le
    have hfin := ret_arith_final (cs := cs) (k := k) (U := Real.sqrt U_sq) (W := Real.sqrt W_sq)
      (R := Real.sqrt R_sq) (pi_x := LP.pi (if π then LP.β else LP.c))
      (Real.sqrt_nonneg _) hle (by rwa [Real.sq_sqrt hR0]) hpi_lb hlam hα hn
    rwa [Real.sq_sqrt hU0, Real.sq_sqrt hW0] at hfin
  have hψ_cont : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
      ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ :=
    continuous_ψ P S _ _ _ _ _ π
  have hU_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω''‖ ^ 2
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun t _ => ?_
    split_ifs
    · refine continuous_finset_sum _ fun ω'' _ => ?_
      have hop_cont : ∀ (a : TC.Addr P.L) (M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
          (f : LC.Theta1 k (TC.Dat k) → PsiCfg P k (TC.Dat k) → ℂ),
          Continuous M → Continuous f →
          Continuous fun θ => (psiRegs P k (TC.Dat k)).op1 a (M θ) *ᵥ f θ := fun a M f hM hf =>
        continuous_pi fun ω => continuous_finset_sum _ fun ω' _ => by
          have hent : Continuous fun θ => ((psiRegs P k (TC.Dat k)).op1 a (M θ)) ω ω' := by
            simp only [TC.Regs.op1, TC.Lens.op_apply]
            cases ((psiRegs P k (TC.Dat k)).lens a).link ω ω' with
            | none => exact continuous_const
            | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
          exact hent.mul ((continuous_apply ω').comp hf)
      have hv_cont : Continuous fun θ => Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)) :=
        continuous_pi fun ω => continuous_finset_sum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp
            (hop_cont .ref D_op _ hD_cont (hop_cont (Oreg t) E_op _ hE_cont hψ_cont)))
      exact (((continuous_apply ω'').comp hv_cont).norm).pow 2
    · exact continuous_const
  have hW_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finset_sum _ fun s hs => continuous_finset_sum _ fun t ht => ?_
    split_ifs
    · have heq : ∀ θ,
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re =
          ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω''‖ ^ 2 := fun θ =>
        (weighted_vector_normSq P (outTheta_pos LP π).le cs.lam_pos.le (D_op θ) (E_op θ) hs ht _).symm
      simp_rw [heq]
      refine continuous_finset_sum _ fun ω'' _ => ?_
      have hop_cont : ∀ (a : TC.Addr P.L) (M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
          (f : LC.Theta1 k (TC.Dat k) → MidCfg P k (TC.Dat k) → ℂ),
          Continuous M → Continuous f →
          Continuous fun θ => (midRegs P k (TC.Dat k)).op1 a (M θ) *ᵥ f θ := fun a M f hM hf =>
        continuous_pi fun ω => continuous_finset_sum _ fun ω' _ => by
          have hent : Continuous fun θ => ((midRegs P k (TC.Dat k)).op1 a (M θ)) ω ω' := by
            simp only [TC.Regs.op1, TC.Lens.op_apply]
            cases ((midRegs P k (TC.Dat k)).lens a).link ω ω' with
            | none => exact continuous_const
            | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
          exact hent.mul ((continuous_apply ω').comp hf)
      have hEt_cont : Continuous fun θ => (E_op θ)ᵀ :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp ((continuous_apply j).comp hE_cont)
      have hlin_cont : ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
          (f : LC.Theta1 k (TC.Dat k) → β → ℂ), Continuous f → Continuous fun θ => M *ᵥ f θ :=
        fun M f hf => continuous_pi fun ω => continuous_finset_sum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp hf)
      have hv_cont : Continuous fun θ =>
          weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ := by
        have hEq : (fun θ =>
            weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) =
          fun θ => braPair P k (TC.Dat k) t *ᵥ (KtMid P k (TC.Dat k) π (outTheta LP π) t *ᵥ
            ((midRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((midRegs P k (TC.Dat k)).op1 .out (E_op θ)ᵀ *ᵥ
                (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
                  (braFO P k (TC.Dat k) s *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))))) :=
          funext fun θ => by simp only [weightedVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hEq]
        refine hlin_cont _ _ (hlin_cont _ _ (hop_cont .ref D_op _ hD_cont
          (hop_cont .out (fun θ => (E_op θ)ᵀ) _ hEt_cont (hlin_cont _ _ (hlin_cont _ _ hψ_cont)))))
      exact (((continuous_apply ω'').comp hv_cont).norm).pow 2
    · exact continuous_const
  have hint := integral_mono hU_int ((hW_int.const_mul 2).add (integrable_const _)) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hW_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint
  rw [c3Ret_eq]
  linarith

/-- Wrapper for `retained` from `P.ErrLE ε` (R21). -/
theorem retained_of_errLE {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nRet cs ≤ 2 ^ k) {ε : ℝ}
    (hP : P.ErrLE ε) (hsmall : ε ≤ c0Ord * LP.score) :
    ∃ π : Bool, ∃ D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k),
      ((π = true ∧ D_op = (fun θ => TC.defect θ.Yh) ∧ E_op = fun _ => 1) ∨
       (π = false ∧ D_op = (fun θ => TC.defect θ.Xh) ∧ E_op = fun θ => TC.defect θ.Zh)) ∧
      c3Ret * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
              ((Qs P k (TC.Dat k) s *
                Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
                Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
           else 0) ∂LC.mu1 k (TC.Dat k) :=
  retained P hPB LP S hCount hγ hlam hα hn (fun _ => hP _ _ _ _) hsmall

/-- Path-0 version of `retained`: requires only path-0 trace-distance accuracy `≤ ε` on the
regime-1 family. -/
theorem retained_of_pathZero {D k : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hPB : PortBound)
    {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (hCount : P.CountLE LP.mA LP.mB)
    (hγ : 4 * Cs ^ 4 * cs.γ ^ 2 ≤ 1 / 64)
    (hlam : cs.lam ≤ retLamMax) (hα : cs.α ≤ retAlphaMax)
    (hn : nRet cs ≤ 2 ^ k) {ε : ℝ}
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
      c3Ret * LP.pi (if π then LP.β else LP.c) ≤
        ∫ θ, ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
          (if s < t then
            (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
              ((Qs P k (TC.Dat k) s *
                Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
                Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
           else 0) ∂LC.mu1 k (TC.Dat k) := by
  obtain ⟨π, D_op, E_op, hDE, hord⟩ :=
    ordered_mass_of_pathZero P hPB LP S hCount hγ ((nOrd_le_nRet cs).trans hn) hε hsmall
  refine ⟨π, D_op, E_op, hDE, ?_⟩
  have hD_norm : ∀ θ, ‖D_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact TC.norm_defect_le _
  have hE_norm : ∀ θ, ‖E_op θ‖ ≤ 1 := fun θ => by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact TC.norm_one_le
    · exact TC.norm_defect_le _
  have hD_cont : Continuous D_op := by
    rcases hDE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact TC.continuous_defect.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    · exact TC.continuous_defect.comp (continuous_fst.comp continuous_fst)
  have hE_cont : Continuous E_op := by
    rcases hDE with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact continuous_const
    · exact TC.continuous_defect.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hε_le : ε ≤ LP.pi (if π then LP.β else LP.c) := by
    have hsc_pos : 0 < LP.score := by
      rw [TC.LowParams.score]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (LP.pi_pos LP.β_pos) (LP.pi_pos LP.c_pos)))
        (LP.η_pos LP.β_pos)) (LP.η_pos LP.c_pos)
    have hmin := (hsmall.trans (by nlinarith [c0Ord_le_one, hsc_pos])).trans (score_le_min_pi LP)
    cases π
    · exact hmin.trans (min_le_right _ _)
    · exact hmin.trans (min_le_left _ _)
  have hpi_lb : cs.δ / (4 : ℝ) ^ k ≤ LP.pi (if π then LP.β else LP.c) :=
    LP.δ_div_N_le_pi (by cases π <;> simp)
  have hpt : ∀ θ : LC.Theta1 k (TC.Dat k),
      (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω''‖ ^ 2
        else 0) ≤
      2 * (∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) +
      (c2Ord / 2) * LP.pi (if π then LP.β else LP.c) := by
    intro θ
    set v := ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ
    set U_sq := ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
      if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
        ‖(Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ v))) ω''‖ ^ 2
      else 0
    set W_sq := ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
      if s < t then
        (star v ⬝ᵥ
          ((Qs P k (TC.Dat k) s *
            Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
            Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ v)).re
      else 0
    set R_sq := ∑ s ∈ slotSet P (!π), ∑ ω' : MidCfg P k (TC.Dat k),
      ‖(braFO P k (TC.Dat k) s *ᵥ v) ω'‖ ^ 2
    have hU0 : 0 ≤ U_sq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact Finset.sum_nonneg fun _ _ => sq_nonneg _; exact le_rfl
    have hW0 : 0 ≤ W_sq := Finset.sum_nonneg fun s hs => Finset.sum_nonneg fun t ht => by
      split_ifs
      · rw [← weighted_vector_normSq P (outTheta_pos LP π).le cs.lam_pos.le (D_op θ) (E_op θ) hs ht v]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    have hR0 : 0 ≤ R_sq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle := retained_pointwise_le P hPB LP S hCount (hlam.trans retLamMax_le_quarter) π θ
      (hD_norm θ) (hE_norm θ)
    have hR_le : R_sq ≤ 133 * LP.pi (if π then LP.β else LP.c) :=
      sum_normSq_braFO_le_pi_of_pathZero P hPB LP S hCount ((nOrd_le_nRet cs).trans hn) π θ
        (hε θ) hε_le
    have hfin := ret_arith_final (cs := cs) (k := k) (U := Real.sqrt U_sq) (W := Real.sqrt W_sq)
      (R := Real.sqrt R_sq) (pi_x := LP.pi (if π then LP.β else LP.c))
      (Real.sqrt_nonneg _) hle (by rwa [Real.sq_sqrt hR0]) hpi_lb hlam hα hn
    rwa [Real.sq_sqrt hU0, Real.sq_sqrt hW0] at hfin
  have hψ_cont : Continuous fun θ : LC.Theta1 k (TC.Dat k) =>
      ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ :=
    continuous_ψ P S _ _ _ _ _ π
  have hU_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then ∑ ω'' : RestCfg P k (TC.Dat k),
          ‖(Γ P k (TC.Dat k) s t *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
                ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))) ω''‖ ^ 2
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · refine continuous_finsetSum _ fun ω'' _ => ?_
      have hop_cont : ∀ (a : TC.Addr P.L) (M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
          (f : LC.Theta1 k (TC.Dat k) → PsiCfg P k (TC.Dat k) → ℂ),
          Continuous M → Continuous f →
          Continuous fun θ => (psiRegs P k (TC.Dat k)).op1 a (M θ) *ᵥ f θ := fun a M f hM hf =>
        continuous_pi fun ω => continuous_finsetSum _ fun ω' _ => by
          have hent : Continuous fun θ => ((psiRegs P k (TC.Dat k)).op1 a (M θ)) ω ω' := by
            simp only [TC.Regs.op1, TC.Lens.op_apply]
            cases ((psiRegs P k (TC.Dat k)).lens a).link ω ω' with
            | none => exact continuous_const
            | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
          exact hent.mul ((continuous_apply ω').comp hf)
      have hv_cont : Continuous fun θ => Γ P k (TC.Dat k) s t *ᵥ
          ((psiRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
            ((psiRegs P k (TC.Dat k)).op1 (Oreg t) (E_op θ) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)) :=
        continuous_pi fun ω => continuous_finsetSum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp
            (hop_cont .ref D_op _ hD_cont (hop_cont (Oreg t) E_op _ hE_cont hψ_cont)))
      exact (((continuous_apply ω'').comp hv_cont).norm).pow 2
    · exact continuous_const
  have hW_int : Integrable (fun θ : LC.Theta1 k (TC.Dat k) =>
      ∑ s ∈ slotSet P (!π), ∑ t ∈ slotSet P π,
        if s < t then
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re
        else 0) (LC.mu1 k (TC.Dat k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finsetSum _ fun s hs => continuous_finsetSum _ fun t ht => ?_
    split_ifs
    · have heq : ∀ θ,
          (star (ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ⬝ᵥ
            ((Qs P k (TC.Dat k) s *
              Bt P k (TC.Dat k) π (outTheta LP π) (D_op θ) t *
              Est P k (TC.Dat k) π cs.lam (E_op θ) s t) *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ)).re =
          ∑ ω'' : RestCfg P k (TC.Dat k),
            ‖(weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) ω''‖ ^ 2 := fun θ =>
        (weighted_vector_normSq P (outTheta_pos LP π).le cs.lam_pos.le (D_op θ) (E_op θ) hs ht _).symm
      simp_rw [heq]
      refine continuous_finsetSum _ fun ω'' _ => ?_
      have hop_cont : ∀ (a : TC.Addr P.L) (M : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
          (f : LC.Theta1 k (TC.Dat k) → MidCfg P k (TC.Dat k) → ℂ),
          Continuous M → Continuous f →
          Continuous fun θ => (midRegs P k (TC.Dat k)).op1 a (M θ) *ᵥ f θ := fun a M f hM hf =>
        continuous_pi fun ω => continuous_finsetSum _ fun ω' _ => by
          have hent : Continuous fun θ => ((midRegs P k (TC.Dat k)).op1 a (M θ)) ω ω' := by
            simp only [TC.Regs.op1, TC.Lens.op_apply]
            cases ((midRegs P k (TC.Dat k)).lens a).link ω ω' with
            | none => exact continuous_const
            | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)
          exact hent.mul ((continuous_apply ω').comp hf)
      have hEt_cont : Continuous fun θ => (E_op θ)ᵀ :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp ((continuous_apply j).comp hE_cont)
      have hlin_cont : ∀ {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
          (f : LC.Theta1 k (TC.Dat k) → β → ℂ), Continuous f → Continuous fun θ => M *ᵥ f θ :=
        fun M f hf => continuous_pi fun ω => continuous_finsetSum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp hf)
      have hv_cont : Continuous fun θ =>
          weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
            ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ := by
        have hEq : (fun θ =>
            weightedVec P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op θ) (E_op θ) s t *ᵥ
              ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ) =
          fun θ => braPair P k (TC.Dat k) t *ᵥ (KtMid P k (TC.Dat k) π (outTheta LP π) t *ᵥ
            ((midRegs P k (TC.Dat k)).op1 .ref (D_op θ) *ᵥ
              ((midRegs P k (TC.Dat k)).op1 .out (E_op θ)ᵀ *ᵥ
                (RsMid P k (TC.Dat k) π cs.lam s *ᵥ
                  (braFO P k (TC.Dat k) s *ᵥ
                    ψ P S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r π θ))))) :=
          funext fun θ => by simp only [weightedVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hEq]
        refine hlin_cont _ _ (hlin_cont _ _ (hop_cont .ref D_op _ hD_cont
          (hop_cont .out (fun θ => (E_op θ)ᵀ) _ hEt_cont (hlin_cont _ _ (hlin_cont _ _ hψ_cont)))))
      exact (((continuous_apply ω'').comp hv_cont).norm).pow 2
    · exact continuous_const
  have hint := integral_mono hU_int ((hW_int.const_mul 2).add (integrable_const _)) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hW_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint
  rw [c3Ret_eq]
  linarith

end Main

end

end Indefinite.LApp
