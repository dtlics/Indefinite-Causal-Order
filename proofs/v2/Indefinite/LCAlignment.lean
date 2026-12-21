import Indefinite.LCAlignmentA

/-!
# The ideal records of the regime-2 family and the alignment of the two orders (`LCAlignment`)

LC C34(a)-(d) (the ideal outputs of the regime-2 family `fam2`: records, parity, no `G`, the
marks on `⊥`) and C35 (`eq:alignment`, LApp `[H2]`): for every protocol with error at most `ε`
and every hidden parameter, the corrected outputs of the two orders align,
`‖Π(w_first - √(1-p) S w_second)‖ ≤ 2√ε` with `S = Swap_{FR}`.  The corrections, `Swap_{FR}`,
the records and the generic projector test are in `LCAlignmentA` (imported here; consumers
import this file).

**Paper.**  Appendix B (`sections/force.tex`), `sec:follow`, eq. `(rotations)` and the paragraph
after it: both orders end with the parity `Σ = xy`; the gates `G†, G` see the same bit and
cancel in order first, and neither occurs in order second; "Undo `V_h` or `U_h` on return";
eq. `(alignment)` `‖Π(w_first - √(1-p) S w_second)‖₂ ≤ 2√ε` for `S = Swap_{FR}` and the wiring of
Figure `records` (`sections/lower.tex`, `figures/records`), proved by a projector test on a
control Bell input ("only the first order risks a mark").  The marks: "Occasionally `A` stops
on path `⊥` and `B` does nothing".

**Plan.**  Tier C outline Part 5.3, row `LCAlignment` (deps `LCFamily2`; LC C34-C35,
`[H2]`; projector test with `χ`, FL-16).  lower-bound outline: D6, D7, C34, C35 (statements in
1.G, proofs in 2.D), FL-16, FL-18 and the §5.4 entry `LCAlignment` (`ideal_first`,
`ideal_second` (C34(a)), `ideal_parity` (C34(b)), `ideal_no_G` (C34(c)), `ideal_bot_marks`
(C34(d)), `alignment` (C35)).  lower-bound appendix outline `[H2]`.  Consumer: `LCOrders` (C43,
C45).

## Conventions

* As in `LCAlignmentA`: output ⊗ reference `(Fin 2 × Fin D) × Ref k`, orders `π = false`
  (first, control `0`) and `π = true` (second, control `1`), corrections `alignCorr S π θ`,
  `S = swapFR S`, `alignFirst S = Π^C_0 Π`, `alignSecond S = |0⟩⟨1|_C S Π`, records
  `alignRecord S C e F r` with amplitude `alignRecAmp k`.
* The boxes are `boxA2 S p τ H Y θ`, `boxB2 S θ` (`LCFamily2`); the ideal branches are
  `idealBranch VA VB (basisInput S π) (a, b) = (K_{ab} ⊗ 1) ψ_π` for the labels `(a, b)` shared
  by the two orders (`LCErrorTests`).
* `alignW P S p τ H Y π θ = (C_π ⊗ 1)ᴴ v_π` is the corrected purified output (D7) and
  `alignDiff P S p τ H Y θ = Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second` the vector of
  `eq:alignment`.  Norms of vectors are `√(∑ ω, ‖v ω‖²)` (`‖v‖` on `Pi` types is the sup norm).

## Main statements

* C34(a): `ideal_first`, `ideal_second`: on path 0 with the correct control, the corrected
  ideal branch `(ord f u v, ord g u' v')` is `[v = v']` times the record with `h̃ = h + f + g`,
  data `F = u'`, reference `R = u` and amplitude `√(1-p)` (order first), resp. `F = u`, `R = u'`
  and amplitude `1` (order second); every other branch vanishes there (`alignRecFirst`,
  `alignRecSecond`).  `ideal_align`: the branchwise alignment `Π^C_0 Π w^{id}_first =
  √(1-p) |0⟩⟨1|_C S Π w^{id}_second`.
* C34(b): `ideal_parity` (`P_- (C_πᴴ ρ_id C_π) = 0`), `ideal_parity_trace` (the hypothesis
  `hid` of `minus_part_le` for `C = alignCorr S π θ`), and `alignW_minus_part_le` (C7 for
  `alignW`); `Σ = xy` on the records is `parityZ_mulVec_alignRecord`.
* C34(c): `ideal_no_G` (every ideal branch of both orders is independent of `G`).
* C34(d): `ideal_bot_marks` (in order first the `⊥` component of a branch is the branch itself
  for a mark label of `A`, and zero otherwise).
* C35: `alignment_sq` (`∑ ‖alignDiff‖² ≤ 2(2-p)ε`) and `alignment` (`√(∑ ‖alignDiff‖²) ≤ 2√ε`,
  the plan's form).

## Deviations

* The plan's `Π *ᵥ (w first θ - √(1-p) • swapFR *ᵥ w second θ)` is `alignDiff`: `w_π` is taken
  "at the correct control with the control dropped" by `Π^C_0` and `|0⟩⟨1|_C`
  (`alignFirst`, `alignSecond`), and `Π` is applied to both terms.  The bound is first stated
  in squared form with the sharper constant `2(2-p)ε` (`alignment_sq`), then in the plan's form
  (`alignment`), pointwise in `θ` (the paper's `‖·‖₂` over `θ` follows).
* C34(a) is stated branch by branch (the ideal output is the mixture of its branches,
  `idealOut_eq_sum`), with the record amplitudes made explicit; the plan's
  `Pminus * idealOut = 0` is `ideal_parity` for the corrected ideal output `C_πᴴ ρ_id C_π`.
* C34(c) is stated as: replacing `G` by any `G'` does not change any ideal branch.
* All C34 statements hold for every `p`, `τ`, `H`, `Y` (no isometry is needed for the branch
  algebra); `ideal_parity` takes `hp`, `hτ` only to form `idealOut`.

## Proof route

* Branches: `krausOf_boxA2_of_isMark_eq_false` (ordinary, `bot`, `unused` labels: the bias does
  nothing), `krausOf_boxA2_mark` (a mark label of `A` is a combination of mark branches, all
  from path 0 to `⊥`), `krausOf_boxB2`; `switchKrausFull` is `B A` at control `0` and `A B` at
  control `1`; `basisInput_apply`, `targetVec_apply` (the input is `(2n)^{-1/2} ∑_{u,h}
  |path 0, h, u⟩ ⊗ |0⟩_c |u⟩_R |h⟩_{h'}`).  Act with the `flipWire` pieces on basis levels
  (`TC.Sectors.coreOp_apply_lvl_lvl`, `Matrix.single_apply`): order first keeps only (outward
  of `A`) then (return of `B`), where `⟨v'| G_{h+f} G_{h+f}† |v⟩ = [v = v']`
  (`gate2_mul_conjTranspose`); order second keeps only (outward of `B`) then (return of `A`).
  Paths: the return pieces kill path 0, the outward pieces kill path 1, `Π_⊥` and `P_unused`
  kill paths 0 and 1, the ordinary pieces kill `⊥`.
* Corrections: `alignCorrTarget` removes `V_{h̃}` (first) resp. `U_{h̃}` (second) on path 0
  (`conjTranspose_gate2_mul`), leaving `alignRecAmp k • alignRecord …`; the constant is
  `amp2 k ^ 2 * (2n)^{-1/2} * √2`.
* `ideal_align`: `ideal_first`, `ideal_second`, `alignSecond_mul_alignCtrlPathProj` and
  `alignSecond_mulVec_alignRecord` (done).
* `ideal_parity`: `idealOut_eq_sum`; every corrected branch is fixed by `X_h X_{h'}`
  (`parityX_mulVec_alignRecord` on path 0; on `⊥` the correction removes `W_{h̃}` and the
  corrected mark branch is `∑_h |⊥, h + f, v⟩ |u, h⟩`, again fixed).  `ideal_parity_trace`:
  cyclicity of the trace (done).
* `ideal_no_G`: in each surviving product `G` enters as `G_{h̃} G_{h̃}†`.
  `ideal_bot_marks`: the paths of the pieces, as above.
* `alignment_sq`: `alignment_sq_gen` with `T_π = alignCorrOut S π θ`, `boxA2_iso`, `boxB2_iso`
  and `ideal_align` (done).  `alignment`: `Real.sqrt_le_sqrt`, `2(2-p)ε ≤ 4ε` (done).
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Corrected outputs and the ideal records -/

section Outputs

variable {k D : ℕ}

/-- **The corrected purified output** `w_π = (C_π ⊗ 1)ᴴ v_π` (D7) of the regime-2 family on the
basis-control input of the order `π` (the plan's `w π θ`). -/
def alignW (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (p τ : ℝ)
    (H Y : PIdx k) (π : Bool) (θ : Theta2 k) : OmegaOut P (Ref k) (Lab2 k) (Lab2 k) → ℂ :=
  (outRefOp P (Lab2 k) (Lab2 k) (alignCorr S π θ))ᴴ *ᵥ
    final P (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π)

/-- **The vector of `eq:alignment`**: `Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second`. -/
def alignDiff (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k) : OmegaOut P (Ref k) (Lab2 k) (Lab2 k) → ℂ :=
  outRefOp P (Lab2 k) (Lab2 k) (alignFirst S) *ᵥ alignW P S p τ H Y false θ -
    (Real.sqrt (1 - p) : ℂ) •
      (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) *ᵥ alignW P S p τ H Y true θ)

/-- At zero bias the corrected output does not depend on the hidden Paulis `H, Y` (used by
`LCOrders` at `τ = 0`). -/
theorem alignW_tau_zero (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (H Y H' Y' : PIdx k) (π : Bool) (θ : Theta2 k) :
    alignW P S p 0 H Y π θ = alignW P S p 0 H' Y' π θ := by
  simp only [alignW, boxA2_tau_zero]

/-- At zero bias `alignDiff` does not depend on the hidden Paulis `H, Y`. -/
theorem alignDiff_tau_zero (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (H Y H' Y' : PIdx k) (θ : Theta2 k) :
    alignDiff P S p 0 H Y θ = alignDiff P S p 0 H' Y' θ := by
  simp only [alignDiff, alignW, boxA2_tau_zero]

/-- The ideal corrected branches of order first on path 0 at control `0` (C34(a)): for
`(ord f u v, ord g u' v')`, `[v = v'] √(1-p) (2n)^{-1} n^{-1/2}` times the record with
`h̃ = h + f + g`, data `F = u'` (Bell pair `(u_B, F)`) and reference `R = u` (Bell pair
`(R, u_A)`); zero for every other pair of labels. -/
def alignRecFirst (S : TC.Sectors k D) (p : ℝ) :
    Lab2 k → Lab2 k → (Fin 2 × Fin D) × Ref k → ℂ
  | .ord f u v, .ord g u' v' =>
      if v = v' then ((Real.sqrt (1 - p) : ℂ) * alignRecAmp k) • alignRecord S 0 (f + g) u' u
      else 0
  | _, _ => 0

/-- The ideal corrected branches of order second on path 0 at control `1` (C34(a)): for
`(ord f u v, ord g u' v')`, `[v = v'] (2n)^{-1} n^{-1/2}` times the record with `h̃ = h + f + g`,
data `F = u` (Bell pair `(u_A, F)`) and reference `R = u'` (Bell pair `(R, u_B)`); zero for every
other pair of labels. -/
def alignRecSecond (S : TC.Sectors k D) : Lab2 k → Lab2 k → (Fin 2 × Fin D) × Ref k → ℂ
  | .ord f u v, .ord g u' v' =>
      if v = v' then alignRecAmp k • alignRecord S 1 (f + g) u u' else 0
  | _, _ => 0

end Outputs

/-! ### C34: the ideal outputs -/

section Ideal

variable {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ) (H Y : PIdx k) (θ : Theta2 k)

private def pathRecord (path : TC.Path) (C e : Fin 2) (F r : TC.Dat k) :
    (Fin 2 × Fin D) × Ref k → ℂ :=
  fun x => if x.1.1 = C ∧ x.1.2 = S.lvl path (x.2.2.2 + e) F ∧ x.2.1 = 0 ∧
      x.2.2.1 = r then (1 : ℂ) else 0

private theorem parityX_mulVec_pathRecord (path : TC.Path) (C e : Fin 2) (F r : TC.Dat k) :
    parityX S *ᵥ pathRecord S path C e F r = pathRecord S path C e F r := by
  funext ⟨⟨C', i⟩, ⟨c, r', h'⟩⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [parityX, refQubitOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩
  · rw [Finset.sum_eq_single ((C', S.lvl x (h + 1) u), (c, r', h' + 1))]
    · have hX : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h (h + 1) = 1 := by
        fin_cases h <;> simp
      have hX' : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' (h' + 1) = 1 := by
        fin_cases h' <;> simp
      have hadd : (h + 1 = h' + 1 + e) ↔ (h = h' + e) := by
        fin_cases h <;> fin_cases h' <;> fin_cases e <;> decide
      simp only [TC.Sectors.Xh, TC.Sectors.qubitOp_apply_lvl_lvl, and_self, if_true, hX, hX',
        one_mul, pathRecord, TC.Sectors.lvl_inj, hadd]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _ hne
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp only [TC.Sectors.Xh, TC.Sectors.qubitOp_apply_lvl_lvl]
        by_cases h1 : c = c'' ∧ r' = r''
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases h2 : C' = C''
          · subst h2
            by_cases h3 : x = x'' ∧ u = u''
            · rcases h3 with ⟨rfl, rfl⟩
              by_cases hh : h0 = h + 1
              · subst hh
                have hh' : h'' ≠ h' + 1 := fun hh' => hne (by subst hh'; rfl)
                have hzero : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' h'' = 0 := by
                  fin_cases h' <;> fin_cases h'' <;> simp_all
                simp [hzero]
              · have hzero : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h h0 = 0 := by
                  fin_cases h <;> fin_cases h0 <;> simp_all
                simp [hzero]
            · simp [h3]
          · simp [h2]
        · by_cases hc : c = c''
          · have hr : r' ≠ r'' := fun hr => h1 ⟨hc, hr⟩
            simp [hr]
          · simp [hc]
      · simp [TC.Sectors.Xh, TC.Sectors.qubitOp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [pathRecord]
    · intro ⟨⟨C'', i''⟩, ⟨c'', r'', h''⟩⟩ _
      rcases S.lvl_or_unusedLvl i'' with ⟨x'', h0, u'', rfl⟩ | ⟨j'', rfl⟩
      · simp [TC.Sectors.Xh, TC.Sectors.qubitOp]
      · simp [pathRecord]

private theorem amp2_cube_eq :
    amp2 k * amp2 k * amp2 k = alignRecAmp k * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hsq : Real.sqrt (2 * 2 ^ k) = Real.sqrt 2 * Real.sqrt (2 ^ k) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 ^ k)
  simp only [alignRecAmp, amp2, hsq, Complex.ofReal_mul, mul_inv]
  ring

private theorem targetVec_lvl_zero (i : Fin D) (u : TC.Dat k) (h' : Fin 2) :
    targetVec S (i, (u, h')) = if i = S.lvl .zero h' u then amp2 k else 0 := by
  rw [targetVec_apply]
  have hcard : (Fintype.card (TC.Dat k × Fin 2) : ℝ) = 2 * 2 ^ k := by
    rw [Fintype.card_prod, TC.card_dat, Fintype.card_fin]
    push_cast
    ring
  rw [hcard]
  rfl

private theorem idealBranch_basis_apply (VA : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    (VB : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (π : Bool) (a b : Lab2 k)
    (C : Fin 2) (i : Fin D) (c : Fin 2) (u : TC.Dat k) (h' : Fin 2) :
    idealBranch VA VB (basisInput S π) (a, b) ((C, i), (c, u, h')) =
      if C = orderCtrl π ∧ c = 0 then
        amp2 k * (if π then TC.krausOf VA a * TC.krausOf VB b
                  else TC.krausOf VB b * TC.krausOf VA a) i (S.lvl .zero h' u)
      else 0 := by
  rw [idealBranch, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_prod_type,
    basisInput_apply, targetVec_lvl_zero, switchKrausFull, Matrix.of_apply]
  by_cases hc : c = 0
  · subst hc
    cases π
    · fin_cases C <;> simp [orderCtrl, mul_comm]
    · fin_cases C <;> simp [orderCtrl, mul_comm]
  · simp [hc]

private theorem flipWire_apply_lvl (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k)
    (z : TC.Path) (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    flipWire S x y f R G a b i (S.lvl z h u) =
      if z = x then
        match S.e i with
        | Sum.inl (y', h', w) =>
            if y' = y ∧ h' = h + f then (R (h + f) * Matrix.single a b (1 : ℂ) * G h) w u else 0
        | Sum.inr _ => 0
      else 0 := by
  unfold flipWire
  rw [Matrix.sum_apply]
  rcases S.lvl_or_unusedLvl i with ⟨y', h', w, rfl⟩ | ⟨j, rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.e_lvl, Matrix.single_apply]
    by_cases hz : z = x
    · subst hz
      rw [if_pos rfl]
      by_cases hy : y' = y
      · subst hy
        by_cases hh : h' = h + f
        · subst hh
          rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single h]
          · simp
          · intro h0 _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [if_neg (show ¬ (y' = y' ∧ h' = h + f) from fun hp => hh hp.2)]
          refine Finset.sum_eq_zero fun h0 _ => ?_
          have hf : ¬ (h0 + f = h' ∧ h0 = h) := fun h1 => hh (by rw [← h1.1, h1.2])
          simp [hf]
      · rw [if_neg (show ¬ (y' = y ∧ h' = h + f) from fun hp => hy hp.1)]
        refine Finset.sum_eq_zero fun h0 _ => ?_
        simp [Ne.symm hy]
    · rw [if_neg hz]
      refine Finset.sum_eq_zero fun h0 _ => ?_
      simp [Ne.symm hz]
  · simp only [TC.Sectors.coreOp_apply_unusedLvl_left, Finset.sum_const_zero,
      TC.Sectors.e_unusedLvl]
    split_ifs <;> rfl

private theorem flipWire_apply_lvl_eq (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k)
    (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    flipWire S x y f R G a b i (S.lvl x h u) =
      ∑ w : TC.Dat k, (if i = S.lvl y (h + f) w then
        (R (h + f) * Matrix.single a b (1 : ℂ) * G h) w u else 0) := by
  rw [flipWire_apply_lvl, if_pos rfl]
  rcases S.lvl_or_unusedLvl i with ⟨y', h', w', rfl⟩ | ⟨j, rfl⟩
  · simp only [TC.Sectors.e_lvl, TC.Sectors.lvl_inj]
    by_cases h1 : y' = y ∧ h' = h + f
    · rcases h1 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single w']
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg h1]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [if_neg fun h2 => h1 ⟨h2.1, h2.2.1⟩]
  · simp only [TC.Sectors.e_unusedLvl, TC.Sectors.unusedLvl_ne_lvl, ↓reduceIte,
      Finset.sum_const_zero]

private theorem flipWire_mul_flipWire_apply_lvl (x₁ y₁ x₂ y₂ : TC.Path) (f₁ f₂ : Fin 2)
    (R₁ G₁ R₂ G₂ : Fin 2 → CMatrix (TC.Dat k)) (a₁ b₁ a₂ b₂ : TC.Dat k)
    (z : TC.Path) (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    (flipWire S x₁ y₁ f₁ R₁ G₁ a₁ b₁ * flipWire S x₂ y₂ f₂ R₂ G₂ a₂ b₂) i (S.lvl z h u) =
      if z = x₂ ∧ y₂ = x₁ then
        ∑ w : TC.Dat k, if i = S.lvl y₁ (h + (f₁ + f₂)) w then
          (R₁ (h + (f₁ + f₂)) * Matrix.single a₁ b₁ (1 : ℂ) *
            (G₁ (h + f₂) * R₂ (h + f₂)) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w u
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : z = x₂
  · subst hz
    simp_rw [flipWire_apply_lvl_eq S z y₂ f₂ R₂ G₂ a₂ b₂ h u]
    have hsum : ∀ (w : TC.Dat k),
        flipWire S x₁ y₁ f₁ R₁ G₁ a₁ b₁ i (S.lvl y₂ (h + f₂) w) *
          (R₂ (h + f₂) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w u =
        if y₂ = x₁ then
          ∑ w' : TC.Dat k, if i = S.lvl y₁ (h + (f₁ + f₂)) w' then
            (R₁ (h + (f₁ + f₂)) * Matrix.single a₁ b₁ (1 : ℂ) * G₁ (h + f₂)) w' w *
              (R₂ (h + f₂) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w u
          else 0
        else 0 := by
      intro w
      by_cases hy : y₂ = x₁
      · subst hy
        rw [if_pos rfl, flipWire_apply_lvl_eq]
        have hfin : h + f₂ + f₁ = h + (f₁ + f₂) := by
          fin_cases h <;> fin_cases f₁ <;> fin_cases f₂ <;> decide
        rw [hfin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w' _ => by split_ifs <;> simp
      · rw [if_neg hy, flipWire_apply_lvl, if_neg hy, zero_mul]
    calc ∑ j : Fin D, flipWire S x₁ y₁ f₁ R₁ G₁ a₁ b₁ i j *
            ∑ w : TC.Dat k, (if j = S.lvl y₂ (h + f₂) w then
              (R₂ (h + f₂) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w u else 0)
        = ∑ w : TC.Dat k, flipWire S x₁ y₁ f₁ R₁ G₁ a₁ b₁ i (S.lvl y₂ (h + f₂) w) *
            (R₂ (h + f₂) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w u := by
          simp_rw [Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_eq_single (S.lvl y₂ (h + f₂) w)]
            · simp
            · intro j _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = if True ∧ y₂ = x₁ then
            ∑ w' : TC.Dat k, if i = S.lvl y₁ (h + (f₁ + f₂)) w' then
              (R₁ (h + (f₁ + f₂)) * Matrix.single a₁ b₁ (1 : ℂ) *
                (G₁ (h + f₂) * R₂ (h + f₂)) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) w' u
            else 0
          else 0 := by
          simp_rw [hsum]
          by_cases hy : y₂ = x₁
          · simp_rw [if_pos hy]
            rw [if_pos ⟨trivial, hy⟩]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => ?_
            by_cases hi : i = S.lvl y₁ (h + (f₁ + f₂)) w'
            · simp only [if_pos hi]
              have hassoc : R₁ (h + (f₁ + f₂)) * Matrix.single a₁ b₁ (1 : ℂ) *
                  (G₁ (h + f₂) * R₂ (h + f₂)) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h =
                (R₁ (h + (f₁ + f₂)) * Matrix.single a₁ b₁ (1 : ℂ) * G₁ (h + f₂)) *
                  (R₂ (h + f₂) * Matrix.single a₂ b₂ (1 : ℂ) * G₂ h) := by
                simp only [Matrix.mul_assoc]
              rw [hassoc, Matrix.mul_apply]
            · simp [hi]
          · simp [hy]
  · rw [if_neg fun h1 => hz h1.1]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [flipWire_apply_lvl, if_neg hz, mul_zero]

private theorem flipWire_apply_bot_or_unused (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k)
    (i : Fin D) (j : Fin D) (hx : S.path j ≠ some x) :
    flipWire S x y f R G a b i j = 0 := by
  rcases S.lvl_or_unusedLvl j with ⟨z, h, u, rfl⟩ | ⟨r, rfl⟩
  · have hz : z ≠ x := fun hz => hx (by simp [hz])
    rw [flipWire_apply_lvl, if_neg hz]
  · simp [flipWire]

private theorem pathProj_apply_lvl_left (x : TC.Path) (i : Fin D) (j : Fin D) :
    (S.pathProj x) i j = if i = j ∧ S.path j = some x then 1 else 0 := by
  rw [TC.Sectors.pathProj_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem krausOf_boxA2_apply_zero (a : Lab2 k) (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    TC.krausOf (boxA2 S p τ H Y θ) a i (S.lvl .zero h u) =
      match a with
      | .ord f u0 v0 =>
          if u0 = u then
            amp2 k * (Real.sqrt (1 - p) : ℂ) *
              ∑ w : TC.Dat k, if i = S.lvl .one (h + f) w then (gate2 θ.G (h + f))ᴴ w v0 else 0
          else 0
      | .mark f u0 v0 =>
          ((biasCoeffs τ).1 : ℂ) * (branchA2 S p θ (.mark f u0 v0) i (S.lvl .zero h u)) +
          ((biasCoeffs τ).2 : ℂ) * ∑ u', ∑ v',
            ((flowSign f : ℂ) * (pauli H u0 u' * (pauli Y)ᵀ v0 v')) *
              (branchA2 S p θ (.mark f u' v') i (S.lvl .zero h u))
      | .bot => 0
      | .unused => 0 := by
  cases a with
  | ord f u0 v0 =>
    rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
    simp only [branchA2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      flipWire_apply_lvl S .one .zero _ _ _ _ _ .zero h u i, reduceCtorEq, ↓reduceIte, add_zero]
    rw [flipWire_apply_lvl_eq]
    simp only [Pi.one_apply, Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hu : u0 = u
    · subst hu
      rw [if_pos rfl, mul_assoc]
      refine congrArg (amp2 k * ·) (congrArg ((Real.sqrt (1 - p) : ℂ) * ·) ?_)
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hi : i = S.lvl .one (h + f) w
      · rw [if_pos hi, if_pos hi, Finset.sum_eq_single v0]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hi]
    · rw [if_neg hu]
      have hz : ∑ w : TC.Dat k, (if i = S.lvl .one (h + f) w then
          ∑ x : TC.Dat k, (if v0 = x ∧ u0 = u then (gate2 θ.G (h + f))ᴴ w x else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by split_ifs <;> simp [hu]
      simp only [hz, mul_zero]
  | mark f u0 v0 =>
    rw [krausOf_boxA2_mark]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  | bot =>
    rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
    simp only [branchA2, TC.Sectors.pathProj_apply]
    exact if_neg fun hp => by rw [hp.1] at hp; simp at hp
  | unused =>
    rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
    simp only [branchA2, TC.Sectors.unusedProj_apply]
    exact if_neg fun hp => by rw [hp.1] at hp; simp at hp

private theorem branchA2_mark_apply_zero (f : Fin 2) (u' v' : TC.Dat k)
    (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    branchA2 S p θ (.mark f u' v') i (S.lvl .zero h u) =
      if u' = u then
        amp2 k * (Real.sqrt p : ℂ) *
          ∑ w : TC.Dat k, if i = S.lvl .bot (h + f) w then gate2 θ.W (h + f) w v' else 0
      else 0 := by
  simp only [branchA2, Matrix.smul_apply, smul_eq_mul, flipWire_apply_lvl_eq,
    Pi.one_apply, Matrix.mul_one]
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hu : u' = u
  · subst hu
    rw [if_pos rfl, mul_assoc]
    refine congrArg (amp2 k * ·) (congrArg ((Real.sqrt p : ℂ) * ·) ?_)
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hi : i = S.lvl .bot (h + f) w
    · rw [if_pos hi, if_pos hi, Finset.sum_eq_single v']
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hi]
  · rw [if_neg hu]
    have hz : ∑ w : TC.Dat k, (if i = S.lvl .bot (h + f) w then
        ∑ x : TC.Dat k, (if v' = x ∧ u' = u then gate2 θ.W (h + f) w x else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => by split_ifs <;> simp [hu]
    simp only [hz, mul_zero]

private theorem branchA2_mark_apply_zero_of_ne_bot (f : Fin 2) (u' v' : TC.Dat k)
    (h : Fin 2) (u : TC.Dat k) (i : Fin D) (hi : S.path i ≠ some .bot) :
    branchA2 S p θ (.mark f u' v') i (S.lvl .zero h u) = 0 := by
  rw [branchA2_mark_apply_zero]
  split_ifs with hu
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => ?_)
    have hne : i ≠ S.lvl .bot (h + f) w := fun heq => hi (by simp [heq])
    simp [hne]
  · rfl

private theorem krausOf_boxA2_mark_apply_zero_of_ne_bot (f : Fin 2) (u0 v0 : TC.Dat k)
    (h : Fin 2) (u : TC.Dat k) (i : Fin D) (hi : S.path i ≠ some .bot) :
    TC.krausOf (boxA2 S p τ H Y θ) (.mark f u0 v0) i (S.lvl .zero h u) = 0 := by
  rw [krausOf_boxA2_apply_zero]
  simp only [branchA2_mark_apply_zero_of_ne_bot S p θ f _ _ h u i hi, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem krausOf_BA_ord_ord (f g : Fin 2) (u0 v0 u1 v1 : TC.Dat k)
    (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    (TC.krausOf (boxB2 S θ) (.ord g u1 v1) *
        TC.krausOf (boxA2 S p τ H Y θ) (.ord f u0 v0)) i (S.lvl .zero h u) =
      if u0 = u ∧ v0 = v1 then
        amp2 k * amp2 k * (Real.sqrt (1 - p) : ℂ) *
          ∑ w : TC.Dat k, if i = S.lvl .zero (h + (f + g)) w then
            gate2 θ.V (h + (f + g)) w u1 else 0
      else 0 := by
  rw [krausOf_boxB2, krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
  simp only [branchB2, branchA2, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, flipWire_mul_flipWire_apply_lvl]
  simp only [and_self, true_and, and_true, reduceCtorEq, ↓reduceIte, mul_zero, add_zero, zero_add]
  have hcomm : g + f = f + g := add_comm g f
  rw [hcomm]
  have hmid : (gate2 θ.G (h + f) * (gate2 θ.G (h + f))ᴴ) = 1 := gate2_mul_conjTranspose θ.G (h + f)
  simp only [Pi.one_apply, Matrix.mul_one, hmid]
  have hentry : ∀ w : TC.Dat k,
      (gate2 θ.V (h + (f + g)) * Matrix.single u1 v1 (1 : ℂ) *
        Matrix.single v0 u0 (1 : ℂ)) w u =
        if u0 = u ∧ v0 = v1 then gate2 θ.V (h + (f + g)) w u1 else 0 := by
    intro w
    simp only [Matrix.mul_assoc]
    by_cases hv : v0 = v1
    · subst hv
      rw [Matrix.single_mul_single_same, mul_one]
      simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hu : u0 = u
      · subst hu
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single u1]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg fun hp => hu hp.1]
        exact Finset.sum_eq_zero fun x _ => by simp [hu]
    · rw [Matrix.single_mul_single_of_ne (1 : ℂ) u1 v1 v0 (Ne.symm hv), Matrix.mul_zero,
        Matrix.zero_apply, if_neg fun hp => hv hp.2]
  simp_rw [hentry]
  by_cases huv : u0 = u ∧ v0 = v1
  · simp only [if_pos huv]; ring
  · simp [huv]

private theorem krausOf_BA_apply (a b : Lab2 k) (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    (TC.krausOf (boxB2 S θ) b * TC.krausOf (boxA2 S p τ H Y θ) a) i (S.lvl .zero h u) =
      match a, b with
      | .ord f u0 v0, .ord g u1 v1 =>
          if u0 = u ∧ v0 = v1 then
            amp2 k * amp2 k * (Real.sqrt (1 - p) : ℂ) *
              ∑ w : TC.Dat k, if i = S.lvl .zero (h + (f + g)) w then
                gate2 θ.V (h + (f + g)) w u1 else 0
          else 0
      | .mark f u0 v0, .bot =>
          TC.krausOf (boxA2 S p τ H Y θ) (.mark f u0 v0) i (S.lvl .zero h u)
      | _, _ => 0 := by
  have hB_bot : ∀ (j : Fin D), S.path j = some .bot →
      TC.krausOf (boxB2 S θ) b i j =
        match b with
        | .bot => if i = j then 1 else 0
        | _ => 0 := by
    intro j hj
    rw [krausOf_boxB2]
    cases b with
    | ord g u1 v1 =>
      simp only [branchB2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        flipWire_apply_bot_or_unused S .zero .one g _ _ _ _ i j (by rw [hj]; decide),
        flipWire_apply_bot_or_unused S .one .zero g _ _ _ _ i j (by rw [hj]; decide),
        add_zero, mul_zero]
    | mark _ _ _ => simp [branchB2]
    | bot =>
      simp only [branchB2, pathProj_apply_lvl_left, hj, and_true]
    | unused =>
      simp only [branchB2, TC.Sectors.unusedProj_apply]
      rcases S.lvl_or_unusedLvl i with ⟨x, hx, d, rfl⟩ | ⟨r, rfl⟩
      · simp
      · have hne : S.unusedLvl r ≠ j := fun heq => by rw [← heq] at hj; simp at hj
        simp [hne]
  cases a with
  | ord f u0 v0 =>
    cases b with
    | ord g u1 v1 => exact krausOf_BA_ord_ord S p τ H Y θ f g u0 v0 u1 v1 h u i
    | mark _ _ _ => simp [krausOf_boxB2, branchB2]
    | bot =>
      rw [Matrix.mul_apply, krausOf_boxB2]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [krausOf_boxA2_apply_zero]
      simp only [branchB2, pathProj_apply_lvl_left]
      by_cases hj : i = j ∧ S.path j = some .bot
      · rcases hj with ⟨rfl, hjb⟩
        rw [if_pos ⟨rfl, hjb⟩, one_mul]
        split_ifs with hu
        · have hz : ∑ w : TC.Dat k, (if i = S.lvl .one (h + f) w then
              (gate2 θ.G (h + f))ᴴ w v0 else 0) = 0 :=
            Finset.sum_eq_zero fun w _ => by
              have hne : i ≠ S.lvl .one (h + f) w := fun heq => by
                rw [heq] at hjb; simp at hjb
              simp [hne]
          rw [hz, mul_zero]
        · rfl
      · rw [if_neg hj, zero_mul]
    | unused =>
      rw [Matrix.mul_apply, krausOf_boxB2]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [krausOf_boxA2_apply_zero]
      simp only [branchB2, TC.Sectors.unusedProj_apply]
      rcases S.lvl_or_unusedLvl j with ⟨x, hx, d, rfl⟩ | ⟨r, rfl⟩
      · by_cases hi : i = S.lvl x hx d ∧ S.path i = none
        · rcases hi with ⟨rfl, hp⟩; simp at hp
        · rw [if_neg hi, zero_mul]
      · by_cases hi : i = S.unusedLvl r ∧ S.path i = none
        · rw [if_pos hi, one_mul]
          split_ifs with hu
          · have hz : ∑ w : TC.Dat k, (if S.unusedLvl r = S.lvl .one (h + f) w then
                (gate2 θ.G (h + f))ᴴ w v0 else 0) = 0 :=
              Finset.sum_eq_zero fun w _ => by simp
            rw [hz, mul_zero]
          · rfl
        · rw [if_neg hi, zero_mul]
  | mark f u0 v0 =>
    rw [Matrix.mul_apply]
    have hsplit : ∀ j : Fin D,
        TC.krausOf (boxB2 S θ) b i j *
          TC.krausOf (boxA2 S p τ H Y θ) (.mark f u0 v0) j (S.lvl .zero h u) =
        (match b with | .bot => if i = j then 1 else 0 | _ => 0) *
          TC.krausOf (boxA2 S p τ H Y θ) (.mark f u0 v0) j (S.lvl .zero h u) := by
      intro j
      by_cases hjb : S.path j = some .bot
      · have hb := hB_bot j hjb
        change TC.krausOf (boxB2 S θ) b i j * _ = _
        rw [hb]
        cases b <;> simp
      · rw [krausOf_boxA2_mark_apply_zero_of_ne_bot S p τ H Y θ f u0 v0 h u j hjb, mul_zero,
          mul_zero]
    simp_rw [hsplit]
    cases b <;> simp
  | bot =>
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [krausOf_boxA2_apply_zero]; simp
  | unused =>
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [krausOf_boxA2_apply_zero]; simp

private theorem krausOf_AB_apply (a b : Lab2 k) (h : Fin 2) (u : TC.Dat k) (i : Fin D) :
    (TC.krausOf (boxA2 S p τ H Y θ) a * TC.krausOf (boxB2 S θ) b) i (S.lvl .zero h u) =
      match a, b with
      | .ord f u0 v0, .ord g u1 v1 =>
          if u1 = u ∧ v0 = v1 then
            amp2 k * amp2 k *
              ∑ w : TC.Dat k, if i = S.lvl .zero (h + (f + g)) w then
                gate2 θ.U (h + (f + g)) w u0 else 0
          else 0
      | _, _ => 0 := by
  have hB_zero : ∀ j : Fin D,
      TC.krausOf (boxB2 S θ) b j (S.lvl .zero h u) =
        match b with
        | .ord g u1 v1 =>
            if u1 = u then
              amp2 k * (if j = S.lvl .one (h + g) v1 then 1 else 0)
            else 0
        | _ => 0 := by
    intro j
    rw [krausOf_boxB2]
    cases b with
    | ord g u1 v1 =>
      simp only [branchB2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        flipWire_apply_lvl S .one .zero _ _ _ _ _ .zero h u j, reduceCtorEq, ↓reduceIte,
        add_zero, flipWire_apply_lvl_eq, Pi.one_apply, Matrix.one_mul, Matrix.mul_one,
        Matrix.single_apply]
      by_cases hu : u1 = u
      · subst hu
        rw [if_pos rfl]
        congr 1
        by_cases hj : j = S.lvl .one (h + g) v1
        · subst hj
          rw [if_pos rfl, Finset.sum_eq_single v1]
          · simp
          · intro w _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [if_neg hj]
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hw : w = v1
          · subst hw; simp [hj]
          · simp [Ne.symm hw]
      · rw [if_neg hu]
        have hz : ∑ w : TC.Dat k, (if j = S.lvl .one (h + g) w then
            if v1 = w ∧ u1 = u then (1 : ℂ) else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun w _ => by by_cases h1 : j = S.lvl .one (h + g) w <;> simp [h1, hu]
        simp [hz]
    | mark _ _ _ => simp [branchB2]
    | bot =>
      simp only [branchB2, TC.Sectors.pathProj_apply]
      exact if_neg fun hp => by rw [hp.1] at hp; simp at hp
    | unused =>
      simp only [branchB2, TC.Sectors.unusedProj_apply]
      exact if_neg fun hp => by rw [hp.1] at hp; simp at hp
  rw [Matrix.mul_apply]
  simp_rw [hB_zero]
  cases b with
  | ord g u1 v1 =>
    by_cases hu1 : u1 = u
    · subst hu1
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      cases a with
      | ord f u0 v0 =>
        rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
        simp only [branchA2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
          flipWire_apply_lvl S .zero .one _ _ _ _ _ .one (h + g) v1 i, reduceCtorEq, ↓reduceIte,
          mul_zero, zero_add, flipWire_apply_lvl_eq, Pi.one_apply, Matrix.mul_one]
        simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
        have hcomm : h + g + f = h + (f + g) := by
          fin_cases h <;> fin_cases f <;> fin_cases g <;> decide
        rw [hcomm]
        by_cases hv : v0 = v1
        · subst hv
          simp only [and_self, ↓reduceIte]
          calc (amp2 k * ∑ w : TC.Dat k, (if i = S.lvl .zero (h + (f + g)) w then
                  ∑ x : TC.Dat k, (if u0 = x ∧ True then gate2 θ.U (h + (f + g)) w x else 0)
                  else 0)) * amp2 k
              = amp2 k * amp2 k * ∑ w : TC.Dat k, (if i = S.lvl .zero (h + (f + g)) w then
                  gate2 θ.U (h + (f + g)) w u0 else 0) := by
                rw [mul_assoc, mul_comm _ (amp2 k), ← mul_assoc]
                refine congrArg (amp2 k * amp2 k * ·) ?_
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases hi : i = S.lvl .zero (h + (f + g)) w
                · rw [if_pos hi, if_pos hi, Finset.sum_eq_single u0]
                  · simp
                  · intro x _ hne; simp [Ne.symm hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · simp [hi]
            _ = _ := rfl
        · rw [if_neg fun hp => hv hp.2]
          have hz : ∑ w : TC.Dat k, (if i = S.lvl .zero (h + (f + g)) w then
              ∑ x : TC.Dat k, (if u0 = x ∧ v0 = v1 then gate2 θ.U (h + (f + g)) w x else 0)
              else 0) = 0 :=
            Finset.sum_eq_zero fun w _ => by split_ifs <;> simp [hv]
          rw [hz, mul_zero, zero_mul]
      | mark f u0 v0 =>
        rw [krausOf_boxA2_mark]
        have hmz : ∀ f' u' v', branchA2 S p θ (.mark f' u' v') i (S.lvl .one (h + g) v1) = 0 := by
          intro f' u' v'
          simp only [branchA2, Matrix.smul_apply, smul_eq_mul,
            flipWire_apply_lvl S .zero .bot _ _ _ _ _ .one (h + g) v1 i, reduceCtorEq, ↓reduceIte,
            mul_zero]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hmz,
          mul_zero, Finset.sum_const_zero, add_zero, zero_mul]
      | bot =>
        rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
        simp only [branchA2, TC.Sectors.pathProj_apply]
        rw [if_neg fun hp => by rw [hp.1] at hp; simp at hp, zero_mul]
      | unused =>
        rw [krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (by rfl)]
        simp only [branchA2, TC.Sectors.unusedProj_apply]
        rw [if_neg fun hp => by rw [hp.1] at hp; simp at hp, zero_mul]
    · cases a <;> simp [hu1]
  | mark _ _ _ => simp
  | bot => simp
  | unused => simp

private theorem alignCorr_conjTranspose_lvl_zero (π : Bool) (C : Fin 2) (i : Fin D)
    (c : Fin 2) (u : TC.Dat k) (h' : Fin 2) (v : (Fin 2 × Fin D) × Ref k → ℂ)
    (hC : C = orderCtrl π) :
    ((alignCorr S π θ)ᴴ *ᵥ v) ((C, i), (c, u, h')) =
      ∑ j : Fin D, (alignCorrTarget S π θ)ᴴ i j * v ((C, j), (c, u, h')) := by
  subst hC
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [alignCorr, alignCorrOut, alignAtCtrl, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_single, star_one, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (orderCtrl π)]
  · simp
  · intro C' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem alignCorrTarget_conjTranspose_apply_zero (π : Bool) (h : Fin 2) (d : TC.Dat k)
    (i : Fin D) :
    ∑ w : TC.Dat k, (alignCorrTarget S π θ)ᴴ i (S.lvl .zero h w) *
        (if π then gate2 θ.U h else gate2 θ.V h) w d =
      if i = S.lvl .zero h d then 1 else 0 := by
  have hcol : ∀ w : TC.Dat k,
      (alignCorrTarget S π θ)ᴴ i (S.lvl .zero h w) =
        ∑ w' : TC.Dat k, if i = S.lvl .zero h w' then
          ((if π then gate2 θ.U h else gate2 θ.V h)ᴴ) w' w else 0 := by
    intro w
    cases π <;>
    · simp only [alignCorrTarget, alignRot, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
        TC.Sectors.conjTranspose_pathProj, Matrix.conjTranspose_single, star_one,
        Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.one_apply]
      rcases S.lvl_or_unusedLvl i with ⟨x, h0, w', rfl⟩ | ⟨r, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj_apply,
          TC.Sectors.path_lvl, TC.Sectors.lvl_inj, Matrix.single_apply, Fin.sum_univ_two]
        fin_cases h <;> cases x <;> fin_cases h0 <;> simp
      · simp only [TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.pathProj_apply,
          TC.Sectors.unusedLvl_ne_lvl, ↓reduceIte, TC.Sectors.path_unusedLvl, Finset.sum_const_zero,
          add_zero]
        all_goals simp
  simp_rw [hcol, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  have hunit : (if π then gate2 θ.U h else gate2 θ.V h)ᴴ *
      (if π then gate2 θ.U h else gate2 θ.V h) = 1 := by
    cases π <;> simp [conjTranspose_gate2_mul]
  calc ∑ w' : TC.Dat k, ∑ w : TC.Dat k,
          (if i = S.lvl .zero h w' then
            (if π then gate2 θ.U h else gate2 θ.V h)ᴴ w' w *
              (if π then gate2 θ.U h else gate2 θ.V h) w d else 0)
      = ∑ w' : TC.Dat k, if i = S.lvl .zero h w' then
          ((if π then gate2 θ.U h else gate2 θ.V h)ᴴ *
            (if π then gate2 θ.U h else gate2 θ.V h)) w' d else 0 := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        by_cases hi : i = S.lvl .zero h w'
        · simp only [if_pos hi, Matrix.mul_apply]
        · simp [hi]
    _ = if i = S.lvl .zero h d then 1 else 0 := by
        rw [hunit]
        simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single d]
        · simp
        · intro w' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem alignCorrTarget_conjTranspose_apply_bot (h : Fin 2) (d : TC.Dat k) (i : Fin D) :
    ∑ w : TC.Dat k, (alignCorrTarget S false θ)ᴴ i (S.lvl .bot h w) * gate2 θ.W h w d =
      if i = S.lvl .bot h d then 1 else 0 := by
  have hcol : ∀ w : TC.Dat k,
      (alignCorrTarget S false θ)ᴴ i (S.lvl .bot h w) =
        ∑ w' : TC.Dat k, if i = S.lvl .bot h w' then (gate2 θ.W h)ᴴ w' w else 0 := by
    intro w
    simp only [alignCorrTarget, alignRot, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      TC.Sectors.conjTranspose_pathProj, Matrix.conjTranspose_single, star_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.one_apply]
    rcases S.lvl_or_unusedLvl i with ⟨x, h0, w', rfl⟩ | ⟨r, rfl⟩
    · simp only [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj_apply,
        TC.Sectors.path_lvl, TC.Sectors.lvl_inj, Matrix.single_apply, Fin.sum_univ_two]
      fin_cases h <;> cases x <;> fin_cases h0 <;> simp
    · simp [TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.pathProj_apply,
        TC.Sectors.unusedLvl_ne_lvl, TC.Sectors.path_unusedLvl]
  simp_rw [hcol, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  have hunit := conjTranspose_gate2_mul θ.W h
  calc ∑ w' : TC.Dat k, ∑ w : TC.Dat k,
          (if i = S.lvl .bot h w' then (gate2 θ.W h)ᴴ w' w * gate2 θ.W h w d else 0)
      = ∑ w' : TC.Dat k, if i = S.lvl .bot h w' then ((gate2 θ.W h)ᴴ * gate2 θ.W h) w' d else 0 := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        by_cases hi : i = S.lvl .bot h w'
        · simp only [if_pos hi, Matrix.mul_apply]
        · simp [hi]
    _ = if i = S.lvl .bot h d then 1 else 0 := by
        rw [hunit]
        simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single d]
        · simp
        · intro w' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem alignCorrTarget_conjTranspose_apply_of_path_ne (π : Bool) (i j : Fin D)
    (hne : S.path i ≠ S.path j) :
    (alignCorrTarget S π θ)ᴴ i j = 0 := by
  have hneq : i ≠ j := fun heq => hne (congrArg S.path heq)
  cases π <;>
  · simp only [alignCorrTarget, alignRot, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      TC.Sectors.conjTranspose_pathProj, Matrix.conjTranspose_single, star_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.one_apply, hneq, ↓reduceIte]
    rcases S.lvl_or_unusedLvl i with ⟨xi, hi, wi, rfl⟩ | ⟨ri, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨xj, hj, wj, rfl⟩ | ⟨rj, rfl⟩
    · have hxne : xi ≠ xj := fun heq => hne (by simp [heq])
      have hf0 : ¬ (TC.Path.zero = xi ∧ TC.Path.zero = xj) := fun h => hxne (h.1.symm.trans h.2)
      have hfb : ¬ (TC.Path.bot = xi ∧ TC.Path.bot = xj) := fun h => hxne (h.1.symm.trans h.2)
      simp [TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj_apply, Matrix.single_apply,
        hf0, hfb, hxne]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right, TC.Sectors.pathProj_apply]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_left, TC.Sectors.pathProj_apply]
    · simp [TC.Sectors.pathProj_apply]

private theorem alignCtrlPathProj_mulVec_apply (c0 : Fin 2)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (C : Fin 2) (i : Fin D) (r : Ref k) :
    (alignCtrlPathProj S c0 *ᵥ v) ((C, i), r) =
      if C = c0 ∧ S.path i = some .zero then v ((C, i), r) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [alignCtrlPathProj, Matrix.kroneckerMap_apply, Matrix.single_apply,
    TC.Sectors.pathProj_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single C]
  · rw [Finset.sum_eq_single i]
    · by_cases h : C = c0 ∧ S.path i = some .zero
      · simp [h.1, h.2]
      · rw [if_neg h]
        split_ifs with hp hc
        · exact absurd ⟨hc.1.symm, hp.2⟩ h
        · rfl
        · rfl
    · intro j _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro C' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have hf : ¬ (c0 = C ∧ c0 = C') := fun h => hne (h.1.symm.trans h.2).symm
    simp [hf]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem alignPathProj_mulVec_apply (x : TC.Path)
    (v : (Fin 2 × Fin D) × Ref k → ℂ) (C : Fin 2) (i : Fin D) (r : Ref k) :
    (alignPathProj S x *ᵥ v) ((C, i), r) =
      if S.path i = some x then v ((C, i), r) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [alignPathProj, Matrix.kroneckerMap_apply, TC.Sectors.pathProj_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single C]
  · rw [Finset.sum_eq_single i]
    · by_cases h : S.path i = some x <;> simp [h]
    · intro j _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro C' _ hne
    exact Finset.sum_eq_zero fun j _ => by simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **C34(a), order first**: on path 0 with control `0`, the corrected ideal branch is the record
state of Figure `records` with amplitude `√(1-p)` (`alignRecFirst`). -/
theorem ideal_first (a b : Lab2 k) :
    alignFirst S *ᵥ ((alignCorr S false θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b)) =
      alignRecFirst S p a b := by
  funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
  rw [alignFirst, alignCtrlPathProj_mulVec_apply]
  by_cases hC : C = 0 ∧ S.path i = some .zero
  · rw [if_pos hC, alignCorr_conjTranspose_lvl_zero S θ false C i c u h' _ hC.1]
    simp_rw [idealBranch_basis_apply S (boxA2 S p τ H Y θ) (boxB2 S θ) false a b C _ c u h']
    simp only [hC.1, orderCtrl, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte, krausOf_BA_apply]
      cases a with
      | ord f u0 v0 =>
        cases b with
        | ord g u1 v1 =>
          simp only [alignRecFirst]
          by_cases hv : v0 = v1
          · rw [if_pos hv]
            by_cases hu : u0 = u
            · subst hu
              simp only [and_self, ↓reduceIte, hv, Pi.smul_apply, smul_eq_mul]
              have hsum : ∑ j : Fin D, (alignCorrTarget S false θ)ᴴ i j *
                    (amp2 k * (amp2 k * amp2 k * (Real.sqrt (1 - p) : ℂ) *
                      ∑ w : TC.Dat k, if j = S.lvl .zero (h' + (f + g)) w then
                        gate2 θ.V (h' + (f + g)) w u1 else 0)) =
                  (Real.sqrt (1 - p) : ℂ) * (amp2 k * amp2 k * amp2 k) *
                    ∑ w : TC.Dat k, (alignCorrTarget S false θ)ᴴ i (S.lvl .zero (h' + (f + g)) w) *
                      gate2 θ.V (h' + (f + g)) w u1 := by
                simp_rw [Finset.mul_sum, mul_ite, mul_zero]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_eq_single (S.lvl .zero (h' + (f + g)) w)]
                · simp only [↓reduceIte]; ring
                · intro j _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              have hct := alignCorrTarget_conjTranspose_apply_zero S θ false (h' + (f + g)) u1 i
              simp only [Bool.false_eq_true, ↓reduceIte] at hct
              rw [hsum, hct, amp2_cube_eq]
              by_cases hi : i = S.lvl .zero (h' + (f + g)) u1
              · simp [hi, alignRecord]; ring
              · simp [hi, alignRecord]
            · simp [hu, alignRecord, Ne.symm hu]
          · simp [hv]
        | _ => simp [alignRecFirst]
      | mark f u0 v0 =>
        cases b with
        | bot =>
          simp only [alignRecFirst, Pi.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hjb : S.path j = some .bot
          · have hzero := alignCorrTarget_conjTranspose_apply_of_path_ne S θ false i j
              (by rw [hC.2, hjb]; decide)
            rw [hzero, zero_mul]
          · rw [krausOf_boxA2_mark_apply_zero_of_ne_bot S p τ H Y θ f u0 v0 h' u j hjb,
              mul_zero, mul_zero]
        | _ => simp [alignRecFirst]
      | _ => simp [alignRecFirst]
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      cases a <;> cases b <;> simp [alignRecFirst]
      split_ifs <;> simp [alignRecord, hc]
  · rw [if_neg hC]
    cases a <;> cases b <;> simp only [alignRecFirst, Pi.zero_apply]
    split_ifs with hv
    · simp only [Pi.smul_apply, smul_eq_mul, alignRecord]
      have hf : ∀ (e : Fin 2) (F r : TC.Dat k),
          ¬ (C = 0 ∧ i = S.lvl .zero (h' + e) F ∧ c = 0 ∧ u = r) := by
        rintro e F r ⟨rfl, rfl, -, -⟩
        exact hC ⟨rfl, by simp⟩
      simp [hf]
    · simp

/-- **C34(a), order second**: on path 0 with control `1`, the corrected ideal branch is the record
state of Figure `records` with amplitude `1` (`alignRecSecond`). -/
theorem ideal_second (a b : Lab2 k) :
    alignCtrlPathProj S 1 *ᵥ ((alignCorr S true θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S true) (a, b)) =
      alignRecSecond S a b := by
  funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
  rw [alignCtrlPathProj_mulVec_apply]
  by_cases hC : C = 1 ∧ S.path i = some .zero
  · rw [if_pos hC, alignCorr_conjTranspose_lvl_zero S θ true C i c u h' _ hC.1]
    simp_rw [idealBranch_basis_apply S (boxA2 S p τ H Y θ) (boxB2 S θ) true a b C _ c u h',
      hC.1, orderCtrl, if_true, true_and]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte, krausOf_AB_apply]
      cases a with
      | ord f u0 v0 =>
        cases b with
        | ord g u1 v1 =>
          simp only [alignRecSecond]
          by_cases hv : v0 = v1
          · rw [if_pos hv]
            by_cases hu : u1 = u
            · subst hu
              simp only [and_self, ↓reduceIte, hv, Pi.smul_apply, smul_eq_mul]
              have hsum : ∑ j : Fin D, (alignCorrTarget S true θ)ᴴ i j *
                    (amp2 k * (amp2 k * amp2 k *
                      ∑ w : TC.Dat k, if j = S.lvl .zero (h' + (f + g)) w then
                        gate2 θ.U (h' + (f + g)) w u0 else 0)) =
                  (amp2 k * amp2 k * amp2 k) *
                    ∑ w : TC.Dat k, (alignCorrTarget S true θ)ᴴ i (S.lvl .zero (h' + (f + g)) w) *
                      gate2 θ.U (h' + (f + g)) w u0 := by
                simp_rw [Finset.mul_sum, mul_ite, mul_zero]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_eq_single (S.lvl .zero (h' + (f + g)) w)]
                · simp only [↓reduceIte]; ring
                · intro j _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              have hct := alignCorrTarget_conjTranspose_apply_zero S θ true (h' + (f + g)) u0 i
              simp only [↓reduceIte] at hct
              rw [hsum, hct, amp2_cube_eq]
              by_cases hi : i = S.lvl .zero (h' + (f + g)) u0
              · simp [hi, alignRecord]
              · simp [hi, alignRecord]
            · simp [hu, alignRecord, Ne.symm hu]
          · simp [hv]
        | _ => simp [alignRecSecond]
      | _ => simp [alignRecSecond]
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      cases a <;> cases b <;> simp [alignRecSecond]
      split_ifs <;> simp [alignRecord, hc]
  · rw [if_neg hC]
    cases a <;> cases b <;> simp only [alignRecSecond, Pi.zero_apply]
    split_ifs with hv
    · simp only [Pi.smul_apply, smul_eq_mul, alignRecord]
      have hf : ∀ (e : Fin 2) (F r : TC.Dat k),
          ¬ (C = 1 ∧ i = S.lvl .zero (h' + e) F ∧ c = 0 ∧ u = r) := by
        rintro e F r ⟨rfl, rfl, -, -⟩
        exact hC ⟨rfl, by simp⟩
      simp [hf]
    · simp

/-- **The branchwise alignment** (C35 step 2, the ideal input of `alignment_sq_gen`):
`Π^C_0 Π C_firstᴴ K_{ab} ψ_first = √(1-p) |0⟩⟨1|_C S Π C_secondᴴ K_{ab} ψ_second` for every
pair of labels. -/
theorem ideal_align (ab : Lab2 k × Lab2 k) :
    alignFirst S *ᵥ ((alignCorr S false θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) ab) =
      (Real.sqrt (1 - p) : ℂ) • (alignSecond S *ᵥ ((alignCorr S true θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S true) ab)) := by
  rcases ab with ⟨a, b⟩
  rw [ideal_first, ← alignSecond_mul_alignCtrlPathProj S, ← Matrix.mulVec_mulVec, ideal_second]
  cases a <;> cases b <;> simp only [alignRecFirst, alignRecSecond, Matrix.mulVec_zero, smul_zero]
  split_ifs
  · rw [Matrix.mulVec_smul, alignSecond_mulVec_alignRecord, smul_smul]
  · simp only [Matrix.mulVec_zero, smul_zero]

private theorem mul_vecMulVec_conjTranspose_align {α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix β α ℂ) (ψ : α → ℂ) :
    K * vecMulVec ψ (star ψ) * Kᴴ = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem corr_idealBranch_parityX (π : Bool) (a b : Lab2 k) :
    parityX S *ᵥ ((alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a, b)) =
      (alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a, b) := by
  have hzero_case : ∀ (a' b' : Lab2 k),
      (∀ i h' u, (if π then TC.krausOf (boxA2 S p τ H Y θ) a' * TC.krausOf (boxB2 S θ) b'
                  else TC.krausOf (boxB2 S θ) b' * TC.krausOf (boxA2 S p τ H Y θ) a')
                  i (S.lvl .zero h' u) = 0) →
      (alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a', b') = 0 := by
    intro a' b' hz
    have hb : idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a', b') = 0 := by
      funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
      rw [idealBranch_basis_apply, hz]
      simp
    rw [hb, Matrix.mulVec_zero]
  have hrec_case : ∀ (c0 : Fin 2) (f g : Fin 2) (u0 v0 u1 v1 : TC.Dat k),
      (alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π)
          (.ord f u0 v0, .ord g u1 v1) =
        alignCtrlPathProj S c0 *ᵥ ((alignCorr S π θ)ᴴ *ᵥ
          idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π)
            (.ord f u0 v0, .ord g u1 v1)) →
      c0 = orderCtrl π →
      parityX S *ᵥ ((alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π)
          (.ord f u0 v0, .ord g u1 v1)) =
      (alignCorr S π θ)ᴴ *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π)
          (.ord f u0 v0, .ord g u1 v1) := by
    intro c0 f g u0 v0 u1 v1 heq hc0
    rw [heq]
    cases π
    · subst hc0
      change parityX S *ᵥ (alignFirst S *ᵥ _) = alignFirst S *ᵥ _
      rw [ideal_first]
      simp only [alignRecFirst]
      split_ifs
      · rw [Matrix.mulVec_smul, parityX_mulVec_alignRecord]
      · simp
    · subst hc0
      change parityX S *ᵥ (alignCtrlPathProj S 1 *ᵥ _) = alignCtrlPathProj S 1 *ᵥ _
      rw [ideal_second]
      simp only [alignRecSecond]
      split_ifs
      · rw [Matrix.mulVec_smul, parityX_mulVec_alignRecord]
      · simp
  cases π
  · cases a with
    | ord f u0 v0 =>
      cases b with
      | ord g u1 v1 =>
        refine hrec_case 0 f g u0 v0 u1 v1 ?_ rfl
        funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
        rw [alignCtrlPathProj_mulVec_apply]
        by_cases hC : C = 0 ∧ S.path i = some .zero
        · rw [if_pos hC]
        · rw [if_neg hC]
          by_cases hC0 : C = 0
          · subst hC0
            rw [alignCorr_conjTranspose_lvl_zero S θ false 0 i c u h' _ rfl]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [idealBranch_basis_apply]
            simp only [orderCtrl, Bool.false_eq_true, ↓reduceIte, true_and]
            split_ifs with hc
            · rw [krausOf_BA_apply]; dsimp only
              split_ifs with huv
              · have hz : ∑ w : TC.Dat k, (if j = S.lvl .zero (h' + (f + g)) w then
                    gate2 θ.V (h' + (f + g)) w u1 else 0) = 0 ∨
                    (alignCorrTarget S false θ)ᴴ i j = 0 := by
                  by_cases hjz : S.path j = some .zero
                  · right
                    exact alignCorrTarget_conjTranspose_apply_of_path_ne S θ false i j
                      (fun heq => hC ⟨rfl, heq.trans hjz⟩)
                  · left
                    refine Finset.sum_eq_zero fun w _ => ?_
                    have hne : j ≠ S.lvl .zero (h' + (f + g)) w := fun heq => hjz (by simp [heq])
                    simp [hne]
                rcases hz with hz | hz
                · simp [hz]
                · rw [hz, zero_mul]
              · simp
            · simp
          · have hzero : ((alignCorr S false θ)ᴴ *ᵥ
                idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)
                  (.ord f u0 v0, .ord g u1 v1)) ((C, i), (c, u, h')) = 0 := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun ⟨C', j⟩ _ => Finset.sum_eq_zero fun ⟨c', u', h''⟩ _ => ?_
              have hC' : C' ≠ 0 → idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)
                  (.ord f u0 v0, .ord g u1 v1) ((C', j), (c', u', h'')) = 0 := fun hne => by
                rw [idealBranch_basis_apply]; simp [orderCtrl, hne]
              by_cases hc' : C' = 0
              · subst hc'
                have hM : (alignCorr S false θ)ᴴ ((C, i), (c, u, h')) ((0, j), (c', u', h'')) = 0 := by
                  simp [alignCorr, alignCorrOut, alignAtCtrl, orderCtrl,
                    Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hC0]
                rw [hM, zero_mul]
              · rw [hC' hc', mul_zero]
            exact hzero
      | mark _ _ _ =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
      | bot =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
      | unused =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
    | mark f u0 v0 =>
      cases b with
      | bot =>
        have hvec : (alignCorr S false θ)ᴴ *ᵥ
            idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false)
              (.mark f u0 v0, .bot) =
            (((biasCoeffs τ).1 : ℂ) * (amp2 k * amp2 k * (Real.sqrt p : ℂ))) •
              pathRecord S .bot 0 f v0 u0 +
            ((biasCoeffs τ).2 : ℂ) • ∑ u', ∑ v',
              ((flowSign f : ℂ) * (pauli H u0 u' * (pauli Y)ᵀ v0 v') *
                (amp2 k * amp2 k * (Real.sqrt p : ℂ))) • pathRecord S .bot 0 f v' u' := by
          have hbranch : ∀ (u' v' : TC.Dat k) (C : Fin 2) (i : Fin D) (c : Fin 2)
              (u : TC.Dat k) (h' : Fin 2),
              (if C = 0 ∧ c = 0 then
                ∑ j : Fin D, (alignCorrTarget S false θ)ᴴ i j *
                  (amp2 k * branchA2 S p θ (.mark f u' v') j (S.lvl .zero h' u))
               else 0) =
              (amp2 k * amp2 k * (Real.sqrt p : ℂ)) * pathRecord S .bot 0 f v' u' ((C, i), (c, u, h')) := by
            intro u' v' C i c u h'
            simp only [pathRecord]
            by_cases hCc : C = 0 ∧ c = 0
            · rw [if_pos hCc]
              simp_rw [branchA2_mark_apply_zero]
              by_cases hu : u' = u
              · subst hu
                simp only [↓reduceIte, hCc.1, hCc.2, true_and, and_true]
                have hsum : ∑ j : Fin D, (alignCorrTarget S false θ)ᴴ i j *
                      (amp2 k * (amp2 k * (Real.sqrt p : ℂ) *
                        ∑ w : TC.Dat k, if j = S.lvl .bot (h' + f) w then
                          gate2 θ.W (h' + f) w v' else 0)) =
                    (amp2 k * amp2 k * (Real.sqrt p : ℂ)) *
                      ∑ w : TC.Dat k, (alignCorrTarget S false θ)ᴴ i (S.lvl .bot (h' + f) w) *
                        gate2 θ.W (h' + f) w v' := by
                  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.sum_eq_single (S.lvl .bot (h' + f) w)]
                  · simp only [↓reduceIte]; ring
                  · intro j _ hne; simp [hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hsum, alignCorrTarget_conjTranspose_apply_bot S θ (h' + f) v' i]
              · simp [hu, Ne.symm hu]
            · rw [if_neg hCc]
              have hf : ¬ (C = 0 ∧ i = S.lvl .bot (h' + f) v' ∧ c = 0 ∧ u = u') :=
                fun h => hCc ⟨h.1, h.2.2.1⟩
              simp [hf]
          funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
          by_cases hC : C = 0
          · subst hC
            rw [alignCorr_conjTranspose_lvl_zero S θ false 0 i c u h' _ rfl]
            simp only [idealBranch_basis_apply S (boxA2 S p τ H Y θ) (boxB2 S θ) false
              (.mark f u0 v0) .bot 0 _ c u h', orderCtrl, Bool.false_eq_true, ↓reduceIte,
              true_and]
            by_cases hc : c = 0
            · subst hc
              simp only [↓reduceIte, krausOf_BA_apply, krausOf_boxA2_apply_zero]
              have hsplit_eq : ∀ x : Fin D,
                  (alignCorrTarget S false θ)ᴴ i x *
                    (amp2 k * (((biasCoeffs τ).1 : ℂ) *
                        branchA2 S p θ (.mark f u0 v0) x (S.lvl .zero h' u) +
                      ((biasCoeffs τ).2 : ℂ) * ∑ u', ∑ v',
                        ((flowSign f : ℂ) * (pauli H u0 u' * (pauli Y)ᵀ v0 v')) *
                          branchA2 S p θ (.mark f u' v') x (S.lvl .zero h' u))) =
                  ((biasCoeffs τ).1 : ℂ) * ((alignCorrTarget S false θ)ᴴ i x *
                    (amp2 k * branchA2 S p θ (.mark f u0 v0) x (S.lvl .zero h' u))) +
                  ((biasCoeffs τ).2 : ℂ) * ∑ u', ∑ v',
                    ((flowSign f : ℂ) * (pauli H u0 u' * (pauli Y)ᵀ v0 v')) *
                      ((alignCorrTarget S false θ)ᴴ i x *
                        (amp2 k * branchA2 S p θ (.mark f u' v') x (S.lvl .zero h' u))) := by
                intro x
                rw [mul_add, mul_add]
                congr 1
                · ring
                · simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => by ring
              simp_rw [hsplit_eq]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have h1 := hbranch u0 v0 0 i 0 u h'
              simp only [and_self, ↓reduceIte] at h1
              rw [h1]
              simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
              congr 1
              · ring
              · congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u' _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v' _ => ?_
                rw [← Finset.mul_sum]
                have h2 := hbranch u' v' 0 i 0 u h'
                simp only [and_self, ↓reduceIte] at h2
                rw [h2]
                ring
            · simp [hc, pathRecord]
          · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, pathRecord,
              hC, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun ⟨C', j⟩ _ => Finset.sum_eq_zero fun ⟨c', u', h''⟩ _ => ?_
            by_cases hc' : C' = 0
            · subst hc'
              have hM : (alignCorr S false θ)ᴴ ((C, i), (c, u, h')) ((0, j), (c', u', h'')) = 0 := by
                simp [alignCorr, alignCorrOut, alignAtCtrl, orderCtrl,
                  Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hC]
              rw [hM, zero_mul]
            · rw [idealBranch_basis_apply]; simp [orderCtrl, hc']
        rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, parityX_mulVec_pathRecord,
          Matrix.mulVec_smul, Matrix.mulVec_sum]
        congr 2
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Matrix.mulVec_smul, parityX_mulVec_pathRecord]
      | ord _ _ _ =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
      | mark _ _ _ =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
      | unused =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
    | bot =>
      rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
    | unused =>
      rw [hzero_case _ _ (fun i h' u => by simp [krausOf_BA_apply]), Matrix.mulVec_zero]
  · cases a with
    | ord f u0 v0 =>
      cases b with
      | ord g u1 v1 =>
        refine hrec_case 1 f g u0 v0 u1 v1 ?_ rfl
        funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
        rw [alignCtrlPathProj_mulVec_apply]
        by_cases hC : C = 1 ∧ S.path i = some .zero
        · rw [if_pos hC]
        · rw [if_neg hC]
          by_cases hC1 : C = 1
          · subst hC1
            rw [alignCorr_conjTranspose_lvl_zero S θ true 1 i c u h' _ rfl]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [idealBranch_basis_apply]
            simp only [orderCtrl, ↓reduceIte, true_and]
            split_ifs with hc
            · rw [krausOf_AB_apply]; dsimp only
              split_ifs with huv
              · have hz : ∑ w : TC.Dat k, (if j = S.lvl .zero (h' + (f + g)) w then
                    gate2 θ.U (h' + (f + g)) w u0 else 0) = 0 ∨
                    (alignCorrTarget S true θ)ᴴ i j = 0 := by
                  by_cases hjz : S.path j = some .zero
                  · right
                    exact alignCorrTarget_conjTranspose_apply_of_path_ne S θ true i j
                      (fun heq => hC ⟨rfl, heq.trans hjz⟩)
                  · left
                    refine Finset.sum_eq_zero fun w _ => ?_
                    have hne : j ≠ S.lvl .zero (h' + (f + g)) w := fun heq => hjz (by simp [heq])
                    simp [hne]
                rcases hz with hz | hz
                · simp [hz]
                · rw [hz, zero_mul]
              · simp
            · simp
          · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun ⟨C', j⟩ _ => Finset.sum_eq_zero fun ⟨c', u', h''⟩ _ => ?_
            by_cases hc' : C' = 1
            · subst hc'
              have hM : (alignCorr S true θ)ᴴ ((C, i), (c, u, h')) ((1, j), (c', u', h'')) = 0 := by
                simp [alignCorr, alignCorrOut, alignAtCtrl, orderCtrl,
                  Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hC1]
              rw [hM, zero_mul]
            · rw [idealBranch_basis_apply]; simp [orderCtrl, hc']
      | mark _ _ _ =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]
      | bot =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]
      | unused =>
        rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]
    | mark _ _ _ =>
      rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]
    | bot =>
      rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]
    | unused =>
      rw [hzero_case _ _ (fun i h' u => by simp [krausOf_AB_apply]), Matrix.mulVec_zero]

/-- **C34(b)** (plan: `Pminus * idealOut = 0`): `X_h X_{h'} = +1` on the whole corrected ideal
output, `P_- (C_πᴴ ρ_id C_π) = 0`, in both orders. -/
theorem ideal_parity (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (π : Bool) :
    ((2⁻¹ : ℂ) • (1 - parityX S)) *
        ((alignCorr S π θ)ᴴ * idealOut (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ)
          (basisInput S π) * alignCorr S π θ) = 0 := by
  rw [idealOut_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
  have h1 := mul_vecMulVec_conjTranspose_align (alignCorr S π θ)ᴴ
    (idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a, b))
  rw [Matrix.conjTranspose_conjTranspose] at h1
  rw [h1]
  set w := (alignCorr S π θ)ᴴ *ᵥ
    idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) (a, b)
  have hw : ((2⁻¹ : ℂ) • (1 - parityX S)) *ᵥ w = 0 := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      corr_idealBranch_parityX S p τ H Y θ π a b, sub_self, smul_zero]
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  calc ∑ z, ((2⁻¹ : ℂ) • (1 - parityX S)) x z * (w z * star (w y))
      = (((2⁻¹ : ℂ) • (1 - parityX S)) *ᵥ w) x * star (w y) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = 0 := by rw [hw, Pi.zero_apply, zero_mul]

/-- C34(b) in the form of the hypothesis `hid` of `minus_part_le` (C7) for the correction
`C = alignCorr S π θ`. -/
theorem ideal_parity_trace (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (π : Bool) :
    (alignCorr S π θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (alignCorr S π θ)ᴴ *
        idealOut (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) (basisInput S π)).trace = 0 := by
  have h := ideal_parity S p τ H Y θ hp hτ π
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h,
    Matrix.trace_zero]

/-- **C34(c)**: `G` does not occur in the ideal output of either order: every ideal branch is
unchanged when `G` is replaced by any `G'` (it cancels in order first, `G_{h̃} G_{h̃}† = 1`, and
is absent in order second). -/
theorem ideal_no_G (π : Bool) (G' : Pair (Bits k)) (ab : Lab2 k × Lab2 k) :
    idealBranch (boxA2 S p τ H Y ((G', θ.U), (θ.V, θ.W))) (boxB2 S ((G', θ.U), (θ.V, θ.W)))
        (basisInput S π) ab =
      idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S π) ab := by
  rcases ab with ⟨a, b⟩
  funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
  rw [idealBranch_basis_apply, idealBranch_basis_apply]
  by_cases hCc : C = orderCtrl π ∧ c = 0
  · rw [if_pos hCc, if_pos hCc]
    refine congrArg (amp2 k * ·) ?_
    cases π
    · simp only [Bool.false_eq_true, ↓reduceIte, krausOf_BA_apply]
      cases a <;> cases b <;>
        simp only [krausOf_boxA2_apply_zero, branchA2_mark_apply_zero]
    · simp only [↓reduceIte, krausOf_AB_apply]
  · rw [if_neg hCc, if_neg hCc]

/-- **C34(d)**: in order first the path-`⊥` component consists exactly of the marks: the `⊥`
part of the branch `(a, b)` is the whole branch if `a` is a mark label of `A`, and zero
otherwise. -/
theorem ideal_bot_marks (a b : Lab2 k) :
    alignPathProj S .bot *ᵥ
        idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b) =
      if a.isMark then idealBranch (boxA2 S p τ H Y θ) (boxB2 S θ) (basisInput S false) (a, b)
      else 0 := by
  funext ⟨⟨C, i⟩, ⟨c, u, h'⟩⟩
  rw [alignPathProj_mulVec_apply]
  cases a with
  | mark f u0 v0 =>
    simp only [Lab2.isMark, ↓reduceIte]
    by_cases hi : S.path i = some .bot
    · rw [if_pos hi]
    · rw [if_neg hi, idealBranch_basis_apply]
      by_cases hCc : C = orderCtrl false ∧ c = 0
      · rw [if_pos hCc]
        simp only [Bool.false_eq_true, ↓reduceIte, krausOf_BA_apply]
        cases b with
        | bot =>
          change 0 = amp2 k * TC.krausOf (boxA2 S p τ H Y θ) (.mark f u0 v0) i (S.lvl .zero h' u)
          rw [krausOf_boxA2_mark_apply_zero_of_ne_bot S p τ H Y θ f u0 v0 h' u i hi, mul_zero]
        | ord _ _ _ => simp
        | mark _ _ _ => simp
        | unused => simp
      · rw [if_neg hCc]
  | ord f u0 v0 =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
    by_cases hi : S.path i = some .bot
    · rw [if_pos hi, idealBranch_basis_apply]
      by_cases hCc : C = orderCtrl false ∧ c = 0
      · rw [if_pos hCc]
        simp only [Bool.false_eq_true, ↓reduceIte, krausOf_BA_apply]
        cases b with
        | ord g u1 v1 =>
          change amp2 k * (if u0 = u ∧ v0 = v1 then
            amp2 k * amp2 k * (Real.sqrt (1 - p) : ℂ) *
              ∑ w : TC.Dat k, (if i = S.lvl .zero (h' + (f + g)) w then
                gate2 θ.V (h' + (f + g)) w u1 else 0)
            else 0) = 0
          split_ifs
          · have hz : ∑ w : TC.Dat k, (if i = S.lvl .zero (h' + (f + g)) w then
                gate2 θ.V (h' + (f + g)) w u1 else 0) = 0 :=
              Finset.sum_eq_zero fun w _ => by
                have hne : i ≠ S.lvl .zero (h' + (f + g)) w := fun heq => by
                  rw [heq] at hi; simp at hi
                simp [hne]
            rw [hz, mul_zero, mul_zero]
          · rw [mul_zero]
        | mark _ _ _ => simp
        | bot => simp
        | unused => simp
      · rw [if_neg hCc]
    · rw [if_neg hi]
  | bot =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
    by_cases hi : S.path i = some .bot
    · rw [if_pos hi, idealBranch_basis_apply]; simp [krausOf_BA_apply]
    · rw [if_neg hi]
  | unused =>
    simp only [Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
    by_cases hi : S.path i = some .bot
    · rw [if_pos hi, idealBranch_basis_apply]; simp [krausOf_BA_apply]
    · rw [if_neg hi]

end Ideal

/-! ### C35: the alignment of the two orders -/

section Alignment

variable {k D : ℕ} [NeZero D] {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {ε : ℝ}
  (S : TC.Sectors k D) {p τ : ℝ} (H Y : PIdx k) (θ : Theta2 k)

/-- C7 for the regime-2 family: `‖P_- w_π(θ)‖² ≤ ε` in both orders (used by `LCOrders` for
`LCResponse.response_bound`). -/
theorem alignW_minus_part_le (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (π : Bool) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P (Lab2 k) (Lab2 k) (parityX S))) *ᵥ
        alignW P S p τ H Y π θ) ω‖ ^ 2 ≤ ε :=
  minus_part_le S hP π (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) (alignCorr S π θ)
    (alignCorr_mem_unitaryGroup S π θ) (ideal_parity_trace S p τ H Y θ hp hτ π)

/-- **C35, squared form** (`eq:alignment`, LApp `[H2]`): for every protocol with
`ErrLE P ε`, every `p ∈ [0, 1]`, `τ ∈ [-1, 1]`, `H`, `Y` and every hidden parameter `θ`,
`∑ ‖Π^C_0 Π w_first - √(1-p) |0⟩⟨1|_C S Π w_second‖² ≤ 2(2-p)ε`. -/
theorem alignment_sq (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2 ≤ 2 * (2 - p) * ε :=
  alignment_sq_gen hP S (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) hp
    (alignCorrOut_mem_unitaryGroup S false θ) (alignCorrOut_mem_unitaryGroup S true θ)
    (fun ab => ideal_align S p τ H Y θ ab)

/-- **C35** (`eq:alignment`, the plan's form): `‖Π(w_first - √(1-p) S w_second)‖ ≤ 2√ε`, with
`w_π` at the correct control and the control dropped. -/
theorem alignment (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  have h := alignment_sq S H Y θ hP hp hτ
  have hε : 0 ≤ ε := hP.nonneg
  have h4 : 2 * (2 - p) * ε ≤ 4 * ε := by nlinarith [mul_nonneg hp.1 hε]
  calc Real.sqrt (∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2) ≤ Real.sqrt (4 * ε) :=
        Real.sqrt_le_sqrt (h.trans h4)
    _ = 2 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 * 2 by norm_num,
          Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]

/-- C7 for the regime-2 family (pointwise): `‖P_- w_π(θ)‖² ≤ ε` in both orders from the
single-pair error bound `P.error (boxA2 S p τ H Y θ) (boxB2 S θ) ≤ ε`. -/
theorem alignW_minus_part_le_of_error (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (hP : P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
      (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε)
    (π : Bool) :
    ∑ ω, ‖(((2⁻¹ : ℂ) • (1 - outRefOp P (Lab2 k) (Lab2 k) (parityX S))) *ᵥ
        alignW P S p τ H Y π θ) ω‖ ^ 2 ≤ ε :=
  minus_part_le_of_error S π (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) hP (alignCorr S π θ)
    (alignCorr_mem_unitaryGroup S π θ) (ideal_parity_trace S p τ H Y θ hp hτ π)

/-- **C35, squared form (pointwise)**: same as `alignment_sq` from the single-pair error bound
`P.error (boxA2 S p τ H Y θ) (boxB2 S θ) ≤ ε`. -/
theorem alignment_sq_of_error (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (hP : P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
      (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    ∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2 ≤ 2 * (2 - p) * ε :=
  alignment_sq_gen_of_error S (boxA2_iso S hp hτ H Y θ) (boxB2_iso S θ) hP hp
    (alignCorrOut_mem_unitaryGroup S false θ) (alignCorrOut_mem_unitaryGroup S true θ)
    (fun ab => ideal_align S p τ H Y θ ab)

/-- **C35 (pointwise)**: same as `alignment` from the single-pair error bound
`P.error (boxA2 S p τ H Y θ) (boxB2 S θ) ≤ ε`. -/
theorem alignment_of_error (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (hP : P.error (TC.krausOf (boxA2 S p τ H Y θ)) (TC.krausOf (boxB2 S θ))
      (TC.krausOf_complete (boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (boxB2_iso S θ)) ≤ ε) :
    Real.sqrt (∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  have h := alignment_sq_of_error S H Y θ hp hτ hP
  have hε : 0 ≤ ε := nonneg_of_error_le hP
  have h4 : 2 * (2 - p) * ε ≤ 4 * ε := by nlinarith [mul_nonneg hp.1 hε]
  calc Real.sqrt (∑ ω, ‖alignDiff P S p τ H Y θ ω‖ ^ 2) ≤ Real.sqrt (4 * ε) :=
        Real.sqrt_le_sqrt (h.trans h4)
    _ = 2 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 * 2 by norm_num,
          Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]

end Alignment

end

end Indefinite.LC
