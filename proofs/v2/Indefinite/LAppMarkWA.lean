import Indefinite.LAppMarkScore
import Indefinite.LAppSumChi
import Indefinite.LCResponse
import Indefinite.LCHistory

/-!
# The `W` variation, part A: `B_L`, prefix bound, and `outputW_le` (`LAppMarkWA`, `[H19]`)

First, self-contained part of the Tier C module `LAppMarkW` (claim `[H19]` of the high range,
Lemma 10).  `Indefinite.LAppMarkW` imports and re-exports this file; consumers (`LAppLemma10`)
import only `Indefinite.LAppMarkW`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:mark` ("Transfer from a mark to
an ordinary call", lines 277–285):
* "For the right derivative `∂_L` of `W` use the coefficient `B_L` of Appendix `sec:follow`.
  On every prefix, `‖B_L v_first‖₂² ≲ pb/N²`.  Indeed, the sign makes the terms for different `s`
  orthogonal.  In each squared norm, cancel the operations after `s` and replace the mark by an
  ordinary path-0 call at ratio `p/(1-p)`.  Use `(counts)` with weight two on unsampled calls.
  The extra Pauli has norm one.  Summing over `L` by the triangle inequality bounds the output term
  in norm by `O(√(pb))`."
* Also Appendix B (`sections/force.tex`, `sec:follow`, Lemma `lem:adaptive`).

**Plan.**  Tier C outline Part 5.8 (row `LAppMarkW`: imports `LAppSumChi`,
`LAppMarkScore`, `LCResponse`, `LCHistory`; consumer `LAppLemma10`), Part 4 resolution R16
(`LAppMarkW` keeps only `[H19]`; `eq_phase` is `LCPhase`); lower-bound appendix outline claim `[H19]`
(Part 1.D and Part 2.D steps (1)–(4)) and §5.4 entry `LAppMarkW` (`BL`, `BL_prefix_le`,
`outputW_le`).

## Names (plan / paper → Lean)

| plan / paper | here |
|---|---|
| `B_L = N⁻¹ ∑_{s marked} x_s J_s(R) Lᵀ_{v_s}` (compressed by `𝒲`) | `markBW_r`, `markBW`, `BL`, `BL_prefix_r`, `BL_prefix` |
| `markSign_s` orthogonality (`[H19]` (1)) | `markSign_cancel_slot` |
| Pauli orthogonality across `L` (`[H19]` (5)) | `pauli_orth_slot_mark` |
| mark-to-ordinary comparison (`[H19]` (2)) | `mark_le_ord_slot` |
| `BL_prefix_le` (`[H19]` (1)–(3)) | `sum_BL_prefix_r_sq_le`, `BL_prefix_sq_le`, `BL_final_sq_le`, `BL_prefix_le`, `BL_le` |
| `outputW_le` (`[H19]` (4)) | `weightedMarkTest_eq_sum_BL`, `outputW_pt_le_of_unitary`, `outputW_le_L2_of_unitary`, `outputW_le` |

## Conventions & Consumer Interface

* **Exact match with `LCWeights.WeightData`:** `markW_refEnvRegs L k` matches `LC.wtRefEnvRegs L k`
  definitionally, `markBW P des a L s` matches `W.BW L s` (for the sampled `WeightData` built from
  `des` and `a`), `BL P des a L` matches `W.BL L`, and `weightedMarkTest P S des a` (from
  `LAppMarkScore`) matches `W.MW`.
* **Unit-correction generality:** `outputW_pt_le_of_unitary` and `outputW_le_L2_of_unitary` accept
  any output-side unitary `U : CMatrix (Fin 2 × Fin D)` (`Uᴴ * U = 1`, applied as
  `outRefOp (U ⊗ₖ 1)ᴴ`), which commutes trivially with `lift P (BL L)` and covers both
  `LC.markCorr S θ` (`outputW_le`) and `LC.wtCorr S false θ` (`LAppLemma10`).
* **Prefix sample sequences:** for a prefix time `t : ℕ`, `prefixSeqs L des t` consists of all
  record sequences `r` with `∀ j, t ≤ j → r j = none`, avoiding overcounting by `|SampleRec|^{L - t}`
  when summing `‖BL_prefix_r *ᵥ recHistory r t‖²`; at `t = P.L`, `prefixSeqs P.L des P.L = univ`.
* **Small-`λ` threshold:** `cs.lam ≤ 1 / 768` (matching `LAppSumChi.sum_chi_le`).  All statements
  hold at edge cases `k = 0`, `P.L = 0`, `D = 0`, `t = 0`, `t > P.L`, `L = 0`.

## Proof routes

* `markW_devOut_conjTranspose_sum_mulVec_normSq_le`, `devPrefix_conjTranspose_sum_mulVec_normSq_le`:
  build the Stinespring isometry `𝒲 = TC.stine devOut` (`𝒲ᴴ 𝒲 = 1` by `devOut_complete`, so
  `‖𝒲ᴴ‖ = ‖𝒲‖ ≤ 1` by `Matrix.l2_opNorm_conjTranspose`), and evaluate `‖𝒲ᴴ x‖² ≤ ‖x‖²`.
* `suppLE_markBW`: for `j > s`, `markBW_r s L r` does not depend on `r j` (`Ji_dependsBefore`)
  and commutes with `envRegOp j (regKraus des (r j))`; factor out slot `j` and cancel using
  `regKraus_complete`.
* `markSign_cancel_slot`: expand entrywise with `LC.slotOp_apply`, `LC.boxA2_tau_zero`,
  `LC.branchA2`, `LC.flipWire`.  Only `.mark f u v` and `.mark f u' v'` survive `markSignAt s`
  (diagonal in `f`), `Ji` and `(pauli L)ᵀ` are independent of `f`, and
  `(K_{.mark f u v})ᴴ * K_{.mark f u' v'}` is independent of `f` (unitarity of `W_{h + f}`);
  summing `flowSign f` over `f : Fin 2` yields `0`.
* `pauli_orth_slot_mark`: expand `(markBW_r s L₁ r)ᴴ * markBW_r s L₂ r`: `markSignAt s`, `Ji`,
  and `(pauli L)ᵀ` are Hermitian and pairwise commute, giving
  `N⁻² • markProjAt s * Ji² * op1 (.slotOut s) ((pauli L₂ * pauli L₁)ᵀ)`.  In the slot-`s`
  sum over `v, v'`, the data factor is `(pauli L₂ * pauli L₁).trace * |u⟩⟨u'| = 2^k δ_{L₁, L₂} |u⟩⟨u'|`
  (`LC.trace_pauli_mul`); `2 * (2 * 2^k)⁻¹ * 2^k = 1`.
* `mark_le_ord_slot`: compute `S_sᴴ * markProj_s * Ji² * S_s` and `S_sᴴ * ordProj_s * Ji² * S_s`
  on vectors blank at `s`: the mark side gives `p` times the `(R, u_s)`-quadratic form of `Ji²`
  on path `0`, while the ordinary side gives `(1 - p)` times the same path-`0` form (outward piece)
  plus a PSD return piece (path `1`); `regKraus des none` multiplies the ordinary side by `(√2)⁻² = 2⁻¹`.
* `sum_BL_prefix_r_sq_le`: expand the square over `s₁, s₂ < t`; cross terms `s₁ < s₂` vanish by
  canceling slots `j` from `t - 1` down to `s₂ + 1` (`regKraus_complete`) and applying
  `markSign_cancel_slot` (commuting `markBW_r s₁ r` past `S_{s₂}` since `s₁ < s₂`).  Diagonal
  terms cancel down to `s`, apply `pauli_orth_slot_mark` (for single `L`) and `mark_le_ord_slot`
  (`2 p / (1 - p) ≤ 4 p` since `HP.p ≤ 1 / 2`), reverse the cancellation on `recFinal` (`sum_fiber`),
  and apply `LAppCounts.counts_J` (`4 * (2400/λ + 1212000 + 25200) ≤ 17000/λ` for `λ ≤ 1/768`).
* `weightedMarkTest_eq_sum_BL`: rewrite `bellAt .out (.slotOut s)` via `LC.bell_expansion`,
  commute `op1 .out (pauli L)` to the left past `devOut r`, `markSignAt s`, and `Ji s r .ref`,
  and collect `lift P (BL P des a L)`.
* `outputW_pt_le_of_unitary`: commute `outRefOp (U ⊗ₖ 1)ᴴ` past `lift P (BL L)`, apply the
  Euclidean triangle inequality over `L : LC.PIdx k` (`4^k` terms), note each
  `outRefOp (ctrlBotOut S) * op1 .out (pauli L) * outRefOp (U ⊗ₖ 1)ᴴ` is a contraction, and plug
  in `BL_final_sq_le` (`√17000 ≤ 131`).

Private helpers go in the namespace `Indefinite.LApp.LAppMarkWAAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Reference-environment registers, sample prefixes, and `B_L` -/

section Defs

variable {k D : ℕ}

/-- Canonical register layout on `Ref k × Env2 L k` (definitionally `LC.wtRefEnvRegs L k`). -/
def markW_refEnvRegs (L k : ℕ) : TC.Regs (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) L k :=
  TC.Regs.refEnv (LC.refDataLens k) TC.Lens.Lawful.whole.fst.snd

/-- Sample measurement Kraus operator on `Ref k × Env2 L k` for a full record sequence `r`
(lifts under `LC.lift P` to `devOut P (LC.Ref k) (sampleDevice P.L des) r`). -/
def devOutRefEnv (L : ℕ) (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.of fun κ' κ => ∏ j : Fin L, regKraus des (r j) (κ' j) (κ j)

/-- Sample measurement Kraus operator on `Ref k × Env2 L k` restricted to slots `j < t`. -/
def devPrefixRefEnv (L : ℕ) (des : Design (TC.Dat k)) (t : ℕ) (r : SampleSeq L des) :
    CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.of fun κ' κ =>
    ∏ j : Fin L, (if (j : ℕ) < t then regKraus des (r j) else 1) (κ' j) (κ j)

/-- Record sequences padded with `none` from slot `t` onwards (in bijection with prefixes `r_{< t}`;
equals `Finset.univ` when `L ≤ t`). -/
def prefixSeqs (L : ℕ) (des : Design (TC.Dat k)) (t : ℕ) : Finset (SampleSeq L des) :=
  Finset.univ.filter fun r : SampleSeq L des => ∀ j : Fin L, t ≤ (j : ℕ) → r j = none

@[simp] theorem prefixSeqs_of_le (L : ℕ) (des : Design (TC.Dat k)) {t : ℕ} (ht : L ≤ t) :
    prefixSeqs L des t = Finset.univ := by
  ext r
  simp only [prefixSeqs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro j hj
  exact absurd (lt_of_lt_of_le j.isLt ht) (not_lt.mpr hj)

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

theorem lift_devOutRefEnv_eq (des : Design (TC.Dat k)) (r : SampleSeq P.L des) :
    LC.lift P (devOutRefEnv P.L des r) = devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  ext ω' ω
  simp only [LC.lift_apply, devOutRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, devOut, sampleDevice]
  by_cases h1 : ω'.1 = ω.1 <;> by_cases h2 : ω'.2.1 = ω.2.1 <;> simp [h1, h2]

end Defs

namespace LAppMarkWAAux

variable {k D : ℕ}

theorem sum_prod_pair {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    ∑ p : α × β, f p = ∑ a : α, ∑ b : β, f (a, b) :=
  Fintype.sum_prod_type f

theorem lens_pi_op_apply {ι γ V : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq γ]
    [Fintype V] [DecidableEq V]
    (i : ι) (ℓ : TC.Lens γ V) (A : Matrix V V ℂ) (κ₁ κ₂ : ι → γ) :
    (TC.Lens.pi i ℓ).op A κ₁ κ₂ =
      if ∀ j : ι, j ≠ i → κ₁ j = κ₂ j then ℓ.op A (κ₁ i) (κ₂ i) else 0 := by
  simp only [TC.Lens.op_apply, TC.Lens.link, TC.Lens.pi]
  cases h1 : ℓ.get (κ₁ i) <;> cases h2 : ℓ.get (κ₂ i) <;> simp only [Option.elim_none]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rename_i v₁ v₂
    have hiff : Function.update κ₁ i (ℓ.set (κ₁ i) v₂) = κ₂ ↔
        ℓ.set (κ₁ i) v₂ = κ₂ i ∧ ∀ j : ι, j ≠ i → κ₁ j = κ₂ j := by
      constructor
      · intro h; refine ⟨by simpa using congrFun h i, fun j hj => by simpa [hj] using congrFun h j⟩
      · rintro ⟨hi, hj⟩; funext j; by_cases hji : j = i
        · subst hji; simpa using hi
        · simpa [hji] using hj j hji
    by_cases hall : ∀ j, j ≠ i → κ₁ j = κ₂ j
    · by_cases hs : ℓ.set (κ₁ i) v₂ = κ₂ i
      · rw [if_pos (hiff.mpr ⟨hs, hall⟩), Option.elim_some, if_pos hall, if_pos hs]; rfl
      · rw [if_neg (fun h => hs (hiff.mp h).1), Option.elim_none, if_pos hall, if_neg hs]; rfl
    · rw [if_neg (fun h => hall (hiff.mp h).2), Option.elim_none, if_neg hall]

theorem lab2_inField_option_op_apply (A : CMatrix (TC.Dat k))
    (o₁ o₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A o₁ o₂ =
      match o₁, o₂ with
      | some (Sum.inl (.ord f₁ u₁ v₁)), some (Sum.inl (.ord f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
      | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
      | some (Sum.inr (.ord f₁ u₁ v₁)), some (Sum.inr (.ord f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
      | some (Sum.inr (.mark f₁ u₁ v₁)), some (Sum.inr (.mark f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
      | _, _ => 0 := by
  cases o₁ with
  | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
  | some c₁ =>
    cases o₂ with
    | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
    | some c₂ =>
      cases c₁ <;> cases c₂ <;>
        simp only [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
          TC.HasData.inField, TC.Lens.sum, Sum.elim_inl, Sum.elim_inr,
          Sum.map_inl, Sum.map_inr, Option.map_some, Option.bind_some]
      all_goals
        rename_i l₁ l₂
        cases l₁ <;> cases l₂ <;>
          simp [LC.Lab2.uField] <;>
          try (split_ifs <;> rfl)

theorem lab2_outField_option_op_apply (A : CMatrix (TC.Dat k))
    (o₁ o₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A o₁ o₂ =
      match o₁, o₂ with
      | some (Sum.inl (.ord f₁ u₁ v₁)), some (Sum.inl (.ord f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ u₁ = u₂ then A v₁ v₂ else 0
      | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ u₁ = u₂ then A v₁ v₂ else 0
      | some (Sum.inr (.ord f₁ u₁ v₁)), some (Sum.inr (.ord f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ u₁ = u₂ then A v₁ v₂ else 0
      | some (Sum.inr (.mark f₁ u₁ v₁)), some (Sum.inr (.mark f₂ u₂ v₂)) =>
          if f₁ = f₂ ∧ u₁ = u₂ then A v₁ v₂ else 0
      | _, _ => 0 := by
  cases o₁ with
  | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
  | some c₁ =>
    cases o₂ with
    | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
    | some c₂ =>
      cases c₁ <;> cases c₂ <;>
        simp only [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
          TC.HasData.outField, TC.Lens.sum, Sum.elim_inl, Sum.elim_inr,
          Sum.map_inl, Sum.map_inr, Option.map_some, Option.bind_some]
      all_goals
        rename_i l₁ l₂
        cases l₁ <;> cases l₂ <;>
          simp [LC.Lab2.vField] <;>
          try (split_ifs <;> rfl)

theorem slotInLens_op_apply {L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k))
    (κ₁ κ₂ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.slotInLens s).op A κ₁ κ₂ =
      if ∀ j : Fin L, j ≠ s → κ₁ j = κ₂ j then
        (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A (κ₁ s) (κ₂ s)
      else 0 := by
  convert lens_pi_op_apply s _ A κ₁ κ₂

theorem slotOutLens_op_apply {L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k))
    (κ₁ κ₂ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.slotOutLens s).op A κ₁ κ₂ =
      if ∀ j : Fin L, j ≠ s → κ₁ j = κ₂ j then
        (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A (κ₁ s) (κ₂ s)
      else 0 := by
  convert lens_pi_op_apply s _ A κ₁ κ₂

abbrev runRegs (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    TC.Regs (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) P.L k :=
  TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty (LC.refDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd

theorem star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sum_normSq_mulVec_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

theorem sum_normSq_conjTranspose_sum_mulVec_le {ι m : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] (s : Finset ι) (K : ι → CMatrix m) (hK : ∑ r ∈ s, (K r)ᴴ * K r = 1)
    (x : ι → m → ℂ) :
    ∑ ω, ‖(∑ r ∈ s, (K r)ᴴ *ᵥ x r) ω‖ ^ 2 ≤ ∑ r ∈ s, ∑ ω, ‖x r ω‖ ^ 2 := by
  set u : m → ℂ := ∑ r ∈ s, (K r)ᴴ *ᵥ x r
  set Nu : ℝ := ∑ ω, ‖u ω‖ ^ 2
  set Nx : ℝ := ∑ r ∈ s, ∑ ω, ‖x r ω‖ ^ 2
  have hNu0 : 0 ≤ Nu := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNx0 : 0 ≤ Nx := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKu : ∑ r ∈ s, ∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2 = Nu := by
    have h : ∑ r ∈ s, star (K r *ᵥ u) ⬝ᵥ (K r *ᵥ u) = star u ⬝ᵥ u := by
      simp_rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
    simp_rw [star_dotProduct_self, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  have hcs_vec : ∀ a b : m → ℂ,
      ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (∑ ω, ‖a ω‖ ^ 2) * Real.sqrt (∑ ω, ‖b ω‖ ^ 2) := by
    intro a b
    calc ‖star a ⬝ᵥ b‖
        = ‖∑ ω, star (a ω) * b ω‖ := rfl
      _ ≤ ∑ ω, ‖star (a ω) * b ω‖ := norm_sum_le _ _
      _ = ∑ ω, ‖a ω‖ * ‖b ω‖ := by simp
      _ ≤ Real.sqrt (∑ ω, ‖a ω‖ ^ 2) * Real.sqrt (∑ ω, ‖b ω‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ω => ‖a ω‖) (fun ω => ‖b ω‖)
  have hstep : Nu ≤ Real.sqrt Nu * Real.sqrt Nx := by
    have heq : (Nu : ℂ) = ∑ r ∈ s, star (K r *ᵥ u) ⬝ᵥ x r := by
      rw [← star_dotProduct_self u]
      change star u ⬝ᵥ (∑ r ∈ s, (K r)ᴴ *ᵥ x r) = _
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have hre : Nu = (∑ r ∈ s, star (K r *ᵥ u) ⬝ᵥ x r).re := by
      simpa using congrArg Complex.re heq
    calc Nu = (∑ r ∈ s, star (K r *ᵥ u) ⬝ᵥ x r).re := hre
      _ ≤ ‖∑ r ∈ s, star (K r *ᵥ u) ⬝ᵥ x r‖ := Complex.re_le_norm _
      _ ≤ ∑ r ∈ s, ‖star (K r *ᵥ u) ⬝ᵥ x r‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ s, Real.sqrt (∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2) * Real.sqrt (∑ ω, ‖x r ω‖ ^ 2) :=
          Finset.sum_le_sum fun r _ => hcs_vec _ _
      _ ≤ Real.sqrt (∑ r ∈ s, (Real.sqrt (∑ ω, ‖(K r *ᵥ u) ω‖ ^ 2)) ^ 2) *
            Real.sqrt (∑ r ∈ s, (Real.sqrt (∑ ω, ‖x r ω‖ ^ 2)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ = Real.sqrt Nu * Real.sqrt Nx := by
          simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [hKu]
  by_cases h0 : Nu = 0
  · linarith
  · have hpos : 0 < Real.sqrt Nu := Real.sqrt_pos.2 (lt_of_le_of_ne hNu0 (Ne.symm h0))
    have hle : Real.sqrt Nu ≤ Real.sqrt Nx := by
      have hsq : Real.sqrt Nu * Real.sqrt Nu = Nu := Real.mul_self_sqrt hNu0
      nlinarith
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt hNu0, Real.sq_sqrt hNx0] at hsq2

def envProdRefEnv {L : ℕ} (F : Fin L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  (1 : CMatrix (LC.Ref k)) ⊗ₖ Matrix.of fun κ' κ => ∏ j : Fin L, F j (κ' j) (κ j)

theorem envProdRefEnv_one {L : ℕ} :
    envProdRefEnv (k := k) (L := L) (fun _ => 1) = 1 := by
  ext ⟨r', κ'⟩ ⟨r, κ⟩
  simp only [envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases hr : r' = r
  · subst hr
    simp only [true_and, if_true]
    by_cases hκ : κ' = κ
    · subst hκ; simp
    · rw [if_neg hκ]
      have ⟨j, hj⟩ : ∃ j : Fin L, κ' j ≠ κ j := by
        by_contra hall; push Not at hall; exact hκ (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp [hr]

theorem envProdRefEnv_conjTranspose {L : ℕ}
    (F : Fin L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    (envProdRefEnv F)ᴴ = envProdRefEnv fun j => (F j)ᴴ := by
  ext ⟨r', κ'⟩ ⟨r, κ⟩
  simp only [envProdRefEnv, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, star_mul', star_prod]
  by_cases hr : r' = r
  · subst hr; simp
  · simp [hr, Ne.symm hr]

theorem envProdRefEnv_mul {L : ℕ}
    (F G : Fin L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envProdRefEnv F * envProdRefEnv G = envProdRefEnv fun j => F j * G j := by
  ext ⟨r', κ'⟩ ⟨r, κ⟩
  rw [envProdRefEnv, envProdRefEnv, envProdRefEnv, Matrix.mul_apply, sum_prod_pair]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single r']
  · simp only [if_true, one_mul, ite_mul, zero_mul]
    by_cases hr : r' = r
    · subst hr
      simp only [if_true]
      have hprod : ∏ j : Fin L, (F j * G j) (κ' j) (κ j) =
          ∑ κ'' : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
            ∏ j : Fin L, F j (κ' j) (κ'' j) * G j (κ'' j) (κ j) := by
        simp_rw [Matrix.mul_apply]
        exact Fintype.prod_sum fun j c => F j (κ' j) c * G j c (κ j)
      rw [hprod]
      refine Finset.sum_congr rfl fun κ'' _ => ?_
      rw [Finset.prod_mul_distrib]
    · simp [hr]
  · intro r'' _ hr''
    simp [Ne.symm hr'']
  · intro h; exact (h (Finset.mem_univ r')).elim

theorem sum_filter_envProdRefEnv {L : ℕ} (des : Design (TC.Dat k))
    (A : Finset (Fin L)) (G : Fin L → SampleRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, j ∉ A → r j = none),
        envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) =
      envProdRefEnv (fun j => if j ∈ A then ∑ x : SampleRec des, G j x else 1) := by
  ext ⟨r', κ'⟩ ⟨r, κ⟩
  simp only [Matrix.sum_apply, envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases hr : r' = r
  · subst hr
    simp only [if_true]
    let α : Fin L → Type := fun j => if j ∈ A then SampleRec des else Unit
    letI : ∀ j, Fintype (α j) := fun j => by dsimp only [α]; split_ifs <;> infer_instance
    letI : ∀ j, DecidableEq (α j) := fun j => by dsimp only [α]; split_ifs <;> infer_instance
    let φ : ((j : Fin L) → α j) → SampleSeq L des := fun f j =>
      if hj : j ∈ A then cast (by simp [α, hj]) (f j) else none
    have hprod : ∏ j : Fin L, (if j ∈ A then ∑ x : SampleRec des, G j x else 1) (κ' j) (κ j) =
        ∑ f : (j : Fin L) → α j,
          ∏ j : Fin L, (if j ∈ A then G j (φ f j) else 1) (κ' j) (κ j) := by
      have hterm : ∀ j : Fin L,
          (if j ∈ A then ∑ x : SampleRec des, G j x else 1) (κ' j) (κ j) =
            ∑ a : α j, (if hj : j ∈ A then G j (cast (by simp [α, hj]) a) else 1) (κ' j) (κ j) := by
        intro j
        by_cases hj : j ∈ A
        · simp only [hj, if_true, dif_pos, Matrix.sum_apply]
          refine Finset.sum_bij (fun x _ => cast (by simp [α, hj]) x) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ he
            have := congrArg (cast (by simp [α, hj] : α j = SampleRec des)) he
            simpa using this
          · intro a _; exact ⟨cast (by simp [α, hj]) a, Finset.mem_univ _, by simp⟩
          · intro x _; simp
        · simp only [hj, if_false, dif_neg, not_false_eq_true]
          have hsub : Subsingleton (α j) := by rw [show α j = Unit by simp [α, hj]]; infer_instance
          have hu : (Finset.univ : Finset (α j)) = {cast (by simp [α, hj]) ()} := by
            ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact hsub.elim _ _
          rw [hu, Finset.sum_singleton]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A <;> simp [φ, hj]
    rw [hprod]
    symm
    refine Finset.sum_bij (fun f _ => φ f) ?_ ?_ ?_ ?_
    · intro f _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj; simp [φ, hj]
    · intro f₁ _ f₂ _ he
      funext j
      by_cases hj : j ∈ A
      · have h := congrFun he j
        simp only [φ, dif_pos hj] at h
        have := congrArg (cast (by simp [α, hj] : SampleRec des = α j)) h
        simpa using this
      · have hsub : Subsingleton (α j) := by rw [show α j = Unit by simp [α, hj]]; infer_instance
        exact hsub.elim _ _
    · intro seq hseq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseq
      refine ⟨fun j => if hj : j ∈ A then cast (by simp [α, hj]) (seq j) else cast (by simp [α, hj]) (),
        Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ A <;> simp [φ, hj, hseq]
    · intro f _; rfl
  · simp [hr]

theorem suppLT_envProdRefEnv_lt {L : ℕ} (t : ℕ)
    (F : Fin L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hF : ∀ j : Fin L, t ≤ (j : ℕ) → F j = 1) :
    LC.SuppLT t (envProdRefEnv (k := k) F) := by
  intro r r' κ κ'
  simp only [envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  by_cases hr : r = r'
  · subst hr
    simp only [if_true]
    by_cases h : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < t
      · simp [LC.cutEnv_apply, hj]
      · simp [LC.cutEnv_apply, hj, hF j (not_lt.mp hj), h j (not_lt.mp hj)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨j, hj, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hF j hj, hne])
  · simp [hr]

theorem commute_envProdRefEnv_ge_of_suppLT {L : ℕ} {t : ℕ}
    {X : CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : LC.SuppLT t X)
    (F : Fin L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hF : ∀ j : Fin L, (j : ℕ) < t → F j = 1) :
    Commute (envProdRefEnv F) X := by
  show envProdRefEnv F * X = X * envProdRefEnv F
  ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
  have hL : ∑ p : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
        envProdRefEnv F (r₁, κ₁) p * X p (r₂, κ₂) =
      ∑ κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
        (∏ j : Fin L, F j (κ₁ j) (κ j)) * X (r₁, κ) (r₂, κ₂) := by
    rw [sum_prod_pair]
    simp_rw [envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single r₁]
    · simp only [if_true]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ r₁)).elim
  have hR : ∑ p : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
        X (r₁, κ₁) p * envProdRefEnv F p (r₂, κ₂) =
      ∑ κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
        X (r₁, κ₁) (r₂, κ) * (∏ j : Fin L, F j (κ j) (κ₂ j)) := by
    rw [sum_prod_pair]
    simp_rw [envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_eq_single r₂]
    · simp only [if_true]
    · intro r _ hr; simp [hr]
    · intro h; exact (h (Finset.mem_univ r₂)).elim
  rw [Matrix.mul_apply, Matrix.mul_apply, hL, hR]
  let κL : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k) := fun j => if (j : ℕ) < t then κ₁ j else κ₂ j
  let κR : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k) := fun j => if (j : ℕ) < t then κ₂ j else κ₁ j
  rw [Finset.sum_eq_single κL, Finset.sum_eq_single κR]
  · rw [hX r₁ r₂ κL κ₂, hX r₁ r₂ κ₁ κR,
      if_pos (fun j hj => if_neg (not_lt.mpr hj)),
      if_pos (fun j hj => by simp [κR, not_lt.mpr hj])]
    have hcL : LC.cutEnv t κL = LC.cutEnv t κ₁ := funext fun j => by
      simp only [LC.cutEnv_apply, κL]; split_ifs <;> rfl
    have hcR : LC.cutEnv t κR = LC.cutEnv t κ₂ := funext fun j => by
      simp only [LC.cutEnv_apply, κR]; split_ifs <;> rfl
    rw [hcL, hcR, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < t
    · simp [κL, κR, hj, hF j hj]
    · simp [κL, κR, hj]
  · intro κ _ hκ
    by_cases hlt : ∀ j : Fin L, (j : ℕ) < t → κ j = κ₂ j
    · by_cases hge : ∀ j : Fin L, t ≤ (j : ℕ) → κ₁ j = κ j
      · exact absurd (funext fun j => by
          dsimp only [κR]; split_ifs with hj
          · exact hlt j hj
          · exact (hge j (not_lt.mp hj)).symm) hκ
      · rw [hX r₁ r₂ κ₁ κ, if_neg hge, zero_mul]
    · push Not at hlt
      obtain ⟨j, hj, hne⟩ := hlt
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hF j hj, hne]),
        mul_zero]
  · intro h; exact (h (Finset.mem_univ κR)).elim
  · intro κ _ hκ
    by_cases hlt : ∀ j : Fin L, (j : ℕ) < t → κ₁ j = κ j
    · by_cases hge : ∀ j : Fin L, t ≤ (j : ℕ) → κ j = κ₂ j
      · exact absurd (funext fun j => by
          dsimp only [κL]; split_ifs with hj
          · exact (hlt j hj).symm
          · exact hge j (not_lt.mp hj)) hκ
      · rw [hX r₁ r₂ κ κ₂, if_neg hge, mul_zero]
    · push Not at hlt
      obtain ⟨j, hj, hne⟩ := hlt
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hF j hj, hne]),
        zero_mul]
  · intro h; exact (h (Finset.mem_univ κL)).elim

theorem devOutRefEnv_eq_envProd {L : ℕ} (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    devOutRefEnv L des r = envProdRefEnv fun j => regKraus des (r j) :=
  rfl

theorem devPrefixRefEnv_eq_envProd {L : ℕ} (des : Design (TC.Dat k)) (t : ℕ) (r : SampleSeq L des) :
    devPrefixRefEnv L des t r =
      envProdRefEnv fun j => if (j : ℕ) < t then regKraus des (r j) else 1 :=
  rfl

theorem sum_fiber_conj_devOutRefEnv {L : ℕ} (des : Design (TC.Dat k)) {t : ℕ}
    {X : CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : LC.SuppLT t X)
    (r₀ : SampleSeq L des) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
        (devOutRefEnv L des r)ᴴ * X * devOutRefEnv L des r =
      (devPrefixRefEnv L des t r₀)ᴴ * X * devPrefixRefEnv L des t r₀ := by
  let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => t ≤ (j : ℕ)
  let G : Fin L → SampleRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    fun _ x => (regKraus des x)ᴴ * regKraus des x
  have hterm : ∀ r : SampleSeq L des, (∀ j : Fin L, (j : ℕ) < t → r j = r₀ j) →
      (devOutRefEnv L des r)ᴴ * X * devOutRefEnv L des r =
        (devPrefixRefEnv L des t r₀)ᴴ *
          (envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) * X) *
          devPrefixRefEnv L des t r₀ := by
    intro r hr
    let tail : CMatrix (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
      envProdRefEnv fun j => if j ∈ A then regKraus des (r j) else 1
    have hfact : devOutRefEnv L des r = tail * devPrefixRefEnv L des t r₀ := by
      rw [devOutRefEnv_eq_envProd, devPrefixRefEnv_eq_envProd, envProdRefEnv_mul]
      congr 1; funext j
      by_cases hj : (j : ℕ) < t
      · simp [A, not_le.mpr hj, hj, hr j hj]
      · simp [A, not_lt.mp hj, hj]
    have hcomm : Commute tail X := commute_envProdRefEnv_ge_of_suppLT hX _ fun j hj => by
      simp [A, not_le.mpr hj]
    calc (devOutRefEnv L des r)ᴴ * X * devOutRefEnv L des r
        = (devPrefixRefEnv L des t r₀)ᴴ * tailᴴ * X * (tail * devPrefixRefEnv L des t r₀) := by
          rw [hfact, Matrix.conjTranspose_mul]
      _ = (devPrefixRefEnv L des t r₀)ᴴ * ((tailᴴ * tail) * X) * devPrefixRefEnv L des t r₀ := by
          calc (devPrefixRefEnv L des t r₀)ᴴ * tailᴴ * X * (tail * devPrefixRefEnv L des t r₀)
              = (devPrefixRefEnv L des t r₀)ᴴ * (tailᴴ * (X * tail)) * devPrefixRefEnv L des t r₀ := by
                simp only [Matrix.mul_assoc]
            _ = (devPrefixRefEnv L des t r₀)ᴴ * (tailᴴ * (tail * X)) * devPrefixRefEnv L des t r₀ := by
                rw [hcomm.eq]
            _ = (devPrefixRefEnv L des t r₀)ᴴ * ((tailᴴ * tail) * X) * devPrefixRefEnv L des t r₀ := by
                simp only [Matrix.mul_assoc]
      _ = _ := by
          congr 2; congr 1
          simp only [tail, envProdRefEnv_conjTranspose, envProdRefEnv_mul]
          congr 1; funext j; split_ifs <;> simp [G]
  have hsum_eq :
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
          envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) = 1 := by
    let merge : SampleSeq L des → SampleSeq L des := fun r j =>
      if (j : ℕ) < t then r₀ j else r j
    have hbij :
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
            envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) =
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, j ∉ A → r j = none),
            envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) := by
      refine Finset.sum_bij (fun r _ j => if (j : ℕ) < t then none else r j) ?_ ?_ ?_ ?_
      · intro r _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, not_le]
        intro j hj; exact if_pos hj
      · intro r₁ h₁ r₂ h₂ he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        funext j
        by_cases hj : (j : ℕ) < t
        · exact (h₁ j hj).trans (h₂ j hj).symm
        · have h := congrFun he j
          simpa only [if_neg hj] using h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, not_le] at hs
        refine ⟨merge s, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, merge]
          intro j hj; exact if_pos hj, ?_⟩
        funext j
        by_cases hj : (j : ℕ) < t
        · simp [hj, hs j hj]
        · simp [merge, hj]
      · intro r _
        congr 1; funext j
        by_cases hj : j ∈ A
        · have hge : t ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
          simp [hj, not_lt.mpr hge]
        · simp [hj]
    rw [hbij, sum_filter_envProdRefEnv des A G]
    simp_rw [G, regKraus_complete, ite_self]
    exact envProdRefEnv_one
  calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
          (devOutRefEnv L des r)ᴴ * X * devOutRefEnv L des r
      = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
          (devPrefixRefEnv L des t r₀)ᴴ *
            (envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) * X) *
            devPrefixRefEnv L des t r₀ :=
        Finset.sum_congr rfl fun r hr => hterm r (Finset.mem_filter.mp hr).2
    _ = (devPrefixRefEnv L des t r₀)ᴴ *
          ((∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < t → r j = r₀ j),
            envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1)) * X) *
          devPrefixRefEnv L des t r₀ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [hsum_eq, Matrix.one_mul]

theorem sum_prefixSeqs_devPrefixRefEnv_adj_mul {L : ℕ} (des : Design (TC.Dat k)) (t : ℕ) :
    ∑ r ∈ prefixSeqs L des t, (devPrefixRefEnv L des t r)ᴴ * devPrefixRefEnv L des t r = 1 := by
  let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => (j : ℕ) < t
  have heq : prefixSeqs L des t =
      Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, j ∉ A → r j = none) := by
    ext r; simp [prefixSeqs, A]
  have hterm : ∀ r : SampleSeq L des,
      (devPrefixRefEnv L des t r)ᴴ * devPrefixRefEnv L des t r =
        envProdRefEnv (fun j => if j ∈ A then (regKraus des (r j))ᴴ * regKraus des (r j) else 1) := by
    intro r
    rw [devPrefixRefEnv_eq_envProd, envProdRefEnv_conjTranspose, envProdRefEnv_mul]
    congr 1; funext j; by_cases hj : (j : ℕ) < t <;> simp [A, hj]
  rw [heq]; simp_rw [hterm]
  rw [sum_filter_envProdRefEnv des A (fun _ x => (regKraus des x)ᴴ * regKraus des x)]
  simp_rw [regKraus_complete, ite_self]
  exact envProdRefEnv_one

theorem liftRun_envProdRefEnv_single (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (j : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j A =
      LC.liftRun P (envProdRefEnv fun i => if i = j then A else 1) := by
  ext ⟨x₁, r₁, κ₁⟩ ⟨x₂, r₂, κ₂⟩
  simp only [envRegOp_apply, LC.liftRun_apply, envProdRefEnv,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x₁ = x₂ ∧ r₁ = r₂
  · rcases hx with ⟨rfl, rfl⟩
    simp only [true_and, if_true, one_mul]
    by_cases he : Function.update κ₁ j none = Function.update κ₂ j none
    · rw [if_pos he, Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        have hci : κ₁ i = κ₂ i := by simpa [hi] using congrFun he i
        simp [hi, Matrix.one_apply, hci]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rw [if_neg he]
      have ⟨i, hi, hne⟩ : ∃ i : Fin P.L, i ≠ j ∧ κ₁ i ≠ κ₂ i := by
        by_contra hall; push Not at hall; apply he; funext i
        by_cases hij : i = j
        · subst hij; simp
        · simpa [hij] using hall i hij
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [hi, hne])).symm
  · by_cases hx1 : x₁ = x₂
    · have hr : r₁ ≠ r₂ := fun hr => hx ⟨hx1, hr⟩
      simp [hx1, hr]
    · simp [hx1]

theorem lift_envProdRefEnv_single (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (j : Fin P.L) (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j A =
      LC.lift P (envProdRefEnv fun i => if i = j then A else 1) := by
  ext ⟨x₁, r₁, κ₁⟩ ⟨x₂, r₂, κ₂⟩
  simp only [envRegOp_apply, LC.lift_apply, envProdRefEnv,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x₁ = x₂ ∧ r₁ = r₂
  · rcases hx with ⟨rfl, rfl⟩
    simp only [true_and, if_true, one_mul]
    by_cases he : Function.update κ₁ j none = Function.update κ₂ j none
    · rw [if_pos he, Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        have hci : κ₁ i = κ₂ i := by simpa [hi] using congrFun he i
        simp [hi, Matrix.one_apply, hci]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rw [if_neg he]
      have ⟨i, hi, hne⟩ : ∃ i : Fin P.L, i ≠ j ∧ κ₁ i ≠ κ₂ i := by
        by_contra hall; push Not at hall; apply he; funext i
        by_cases hij : i = j
        · subst hij; simp
        · simpa [hij] using hall i hij
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [hi, hne])).symm
  · by_cases hx1 : x₁ = x₂
    · have hr : r₁ ≠ r₂ := fun hr => hx ⟨hx1, hr⟩
      simp [hx1, hr]
    · simp [hx1]

theorem fin2_add_right_inj (a b f : Fin 2) (h : a + f = b + f) : a = b := by
  revert a b f h; decide

theorem fin2_sub_right_inj (a b f : Fin 2) (h : a - f = b - f) : a = b := by
  revert a b f h; decide

theorem fin2_ne_add_of_ne_sub (hx f h' : Fin 2) (h : h' ≠ hx - f) : hx ≠ h' + f := by
  revert hx f h' h; decide

end LAppMarkWAAux

section Defs2

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Single-sample, single-slot `W`-variation coefficient on `Ref k × Env2 P.L k`:
`N⁻¹ Π^mark_s x_s J_s(R)(r) Lᵀ_{v_s}` at `A`-slots, `0` at `B`-slots. -/
def markBW_r (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L)
    (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  if P.pattern s = false then
    (4 ^ k : ℂ)⁻¹ • (LC.markSignAt (LC.Ref k) P.L k s *
      Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref *
      (markW_refEnvRegs P.L k).op1 (.slotOut s) (LC.pauli L)ᵀ)
  else 0

/-- Sample-compressed single-slot `W`-variation coefficient (matches `LCWeights.WeightData.BW L s`). -/
def markBW (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  if P.pattern s = false then
    ∑ r : SampleSeq P.L des,
      (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r
  else 0

/-- **The `W`-variation coefficient `B_L`** (`[H19]`, plan name `BL`; matches
`LCWeights.WeightData.BL L`): `N⁻¹ ∑_{s marked} x_s J_s(R) Lᵀ_{v_s}`, compressed by `𝒲`. -/
def BL (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ s : Fin P.L, markBW P des a L s

/-- Single-sample prefix sum `∑_{s < t} markBW_r s r`. -/
def BL_prefix_r (des : Design (TC.Dat k)) (a : ℝ) (t : ℕ) (L : LC.PIdx k)
    (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => (s : ℕ) < t), markBW_r P des a L s r

/-- Sample-compressed prefix sum `∑_{s < t} markBW s` (equals `BL` when `P.L ≤ t`). -/
def BL_prefix (des : Design (TC.Dat k)) (a : ℝ) (t : ℕ) (L : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => (s : ℕ) < t), markBW P des a L s

theorem BL_prefix_of_le (des : Design (TC.Dat k)) (a : ℝ) {t : ℕ} (ht : P.L ≤ t) (L : LC.PIdx k) :
    BL_prefix P des a t L = BL P des a L := by
  unfold BL_prefix BL
  congr 1
  ext s
  simp [lt_of_lt_of_le s.isLt ht]

theorem markBW_r_of_pattern_true (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) {s : Fin P.L}
    (hs : P.pattern s = true) (r : SampleSeq P.L des) :
    markBW_r P des a L s r = 0 := by
  simp [markBW_r, hs]

theorem markBW_of_pattern_true (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) {s : Fin P.L}
    (hs : P.pattern s = true) :
    markBW P des a L s = 0 := by
  simp [markBW, hs]

theorem lift_markBW_eq (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    LC.lift P (markBW P des a L s) =
      if P.pattern s = false then
        ∑ r : SampleSeq P.L des,
          (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
            LC.lift P (markBW_r P des a L s r) *
            devOut P (LC.Ref k) (sampleDevice P.L des) r
      else 0 := by
  have hlift_sum : ∀ (t : Finset (SampleSeq P.L des))
      (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ r ∈ t, X r) = ∑ r ∈ t, LC.lift P (X r) := by
    intro t X
    classical
    induction t using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert r t hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.lift_add, ih]
  unfold markBW
  split_ifs
  · rw [hlift_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LC.lift_mul, LC.lift_mul, ← LC.lift_conjTranspose, lift_devOutRefEnv_eq]
  · simp [LC.lift]

theorem markBW_r_dependsBefore (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    Records.DependsBefore (Rec := fun _ : Fin P.L => SampleRec des) s
      (fun r => markBW_r P des a L s r) := by
  intro r r' h
  dsimp only [markBW_r]
  split_ifs
  · have hJ : Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref =
        Ji (markW_refEnvRegs P.L k) des P.pattern a s r' .ref :=
      Ji_dependsBefore (markW_refEnvRegs P.L k) des P.pattern a s .ref r r' h
    rw [hJ]
  · rfl

theorem markBW_r_isHermitian (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L)
    (r : SampleSeq P.L des) : (markBW_r P des a L s r).IsHermitian := by
  let ℛ := markW_refEnvRegs P.L k
  have hsignH : (LC.markSignAt (LC.Ref k) P.L k s).IsHermitian :=
    LC.markSignAt_isHermitian (LC.Ref k) P.L k s
  have hJH : (Ji ℛ des P.pattern a s r .ref).IsHermitian :=
    sampleJ_isHermitian ℛ (by simp) (Cu_posDef des P.pattern a s r).posSemidef.isHermitian
  have hLH : (ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ).IsHermitian :=
    ℛ.op1_isHermitian (.slotOut s) (by
      show ((LC.pauli L)ᵀ)ᴴ = (LC.pauli L)ᵀ
      ext i j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        congrFun (congrFun (LC.pauli_isHermitian L).eq j) i)
  have hcomm_sign_op1 : ∀ (addr : TC.Addr P.L) (ha : addr = .ref ∨ addr = .slotIn s)
      (A : CMatrix (TC.Dat k)),
      Commute (LC.markSignAt (LC.Ref k) P.L k s) (ℛ.op1 addr A) := by
    intro addr ha A
    show LC.markSignAt (LC.Ref k) P.L k s * ℛ.op1 addr A =
      ℛ.op1 addr A * LC.markSignAt (LC.Ref k) P.L k s
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    simp only [LC.markSignAt, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases ha with rfl | rfl
    · simp only [ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hκ : κ₁ = κ₂
      · subst hκ; ring
      · simp [hκ]
    · simp only [ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply,
        Matrix.one_apply, LAppMarkWAAux.slotInLens_op_apply,
        LAppMarkWAAux.lab2_inField_option_op_apply]
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [if_true, one_mul]
        by_cases he : ∀ j, j ≠ s → κ₁ j = κ₂ j
        · rw [if_pos he]
          cases h1 : κ₁ s with
          | none => simp
          | some c₁ =>
            cases h2 : κ₂ s with
            | none => simp
            | some c₂ =>
              cases c₁ <;> cases c₂ <;> try simp
              all_goals rename_i l₁ l₂; cases l₁ <;> cases l₂ <;> simp <;>
                try (split_ifs <;> simp_all [mul_comm])
        · rw [if_neg he]; simp
      · simp [hr]
  have hcomm_sign_out : ∀ (B : CMatrix (TC.Dat k)),
      Commute (LC.markSignAt (LC.Ref k) P.L k s) (ℛ.op1 (.slotOut s) B) := by
    intro B
    show LC.markSignAt (LC.Ref k) P.L k s * ℛ.op1 (.slotOut s) B =
      ℛ.op1 (.slotOut s) B * LC.markSignAt (LC.Ref k) P.L k s
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    simp only [LC.markSignAt, Matrix.diagonal_mul, Matrix.mul_diagonal,
      ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_slotOut, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LAppMarkWAAux.slotOutLens_op_apply,
      LAppMarkWAAux.lab2_outField_option_op_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [if_true]
      by_cases he : ∀ j, j ≠ s → κ₁ j = κ₂ j
      · rw [if_pos he]
        cases h1 : κ₁ s with
        | none => simp
        | some c₁ =>
          cases h2 : κ₂ s with
          | none => simp
          | some c₂ =>
            cases c₁ <;> cases c₂ <;> try simp
            all_goals rename_i l₁ l₂; cases l₁ <;> cases l₂ <;> simp <;>
              try (split_ifs <;> simp_all [mul_comm])
      · rw [if_neg he]; simp
    · simp [hr]
  have hcomm_sign_J : Commute (LC.markSignAt (LC.Ref k) P.L k s) (Ji ℛ des P.pattern a s r .ref) := by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    exact (hcomm_sign_op1 .ref (Or.inl rfl) _).mul_right
      (hcomm_sign_op1 (.slotIn s) (Or.inr rfl) _)
  have hcomm_J_L : Commute (Ji ℛ des P.pattern a s r .ref) (ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ) := by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    refine (Commute.sum_left _ _ _ fun H _ => ?_).smul_left _
    exact (ℛ.op1_commute (by simp) _ _).mul_left (ℛ.op1_commute (by simp) _ _)
  unfold markBW_r
  split_ifs
  · show ((4 ^ k : ℂ)⁻¹ • (LC.markSignAt (LC.Ref k) P.L k s *
        Ji ℛ des P.pattern a s r .ref * ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ))ᴴ = _
    have hcoeff : star (4 ^ k : ℂ)⁻¹ = (4 ^ k : ℂ)⁻¹ := by simp
    rw [Matrix.conjTranspose_smul, hcoeff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hLH.eq, hJH.eq, hsignH.eq]
    congr 1
    rw [Matrix.mul_assoc, ← hcomm_sign_J.eq, ← Matrix.mul_assoc,
      ← hcomm_sign_out (LC.pauli L)ᵀ |>.eq, Matrix.mul_assoc, ← hcomm_J_L.eq, ← Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

theorem markBW_isHermitian (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    (markBW P des a L s).IsHermitian := by
  unfold markBW
  split_ifs
  · show (∑ r, (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (markBW_r_isHermitian P des a L s r).eq, Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

theorem suppLE_markBW_r (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L)
    (r : SampleSeq P.L des) : LC.SuppLE (s : ℕ) (markBW_r P des a L s r) := by
  let ℛ := markW_refEnvRegs P.L k
  have hsign : LC.SuppLE (s : ℕ) (LC.markSignAt (LC.Ref k) P.L k s) := by
    intro r₁ r₂ κ₁ κ₂
    simp only [LC.markSignAt, Matrix.diagonal_apply, Prod.mk.injEq]
    have hself : LC.cutEnv ((s : ℕ) + 1) κ₁ s = κ₁ s := by
      simp [LC.cutEnv_apply]
    have hself' : LC.cutEnv ((s : ℕ) + 1) κ₂ s = κ₂ s := by
      simp [LC.cutEnv_apply]
    by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
    · rw [if_pos h]
      have heq : κ₁ = κ₂ ↔ LC.cutEnv ((s : ℕ) + 1) κ₁ = LC.cutEnv ((s : ℕ) + 1) κ₂ := by
        constructor
        · rintro rfl; rfl
        · intro hc; funext j
          by_cases hj : (j : ℕ) < (s : ℕ) + 1
          · simpa [LC.cutEnv_apply, hj] using congrFun hc j
          · exact h j (not_lt.mp hj)
      simp only [heq, hself]
    · rw [if_neg h, if_neg]
      rintro ⟨_, rfl⟩; exact h fun _ _ => rfl
  have hsupp_op1_ref : ∀ A : CMatrix (TC.Dat k), LC.SuppLE (s : ℕ) (ℛ.op1 .ref A) := by
    intro A r₁ r₂ κ₁ κ₂
    simp only [ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
    · rw [if_pos h]
      have heq : κ₁ = κ₂ ↔ LC.cutEnv ((s : ℕ) + 1) κ₁ = LC.cutEnv ((s : ℕ) + 1) κ₂ := by
        constructor
        · rintro rfl; rfl
        · intro hc; funext j
          by_cases hj : (j : ℕ) < (s : ℕ) + 1
          · simpa [LC.cutEnv_apply, hj] using congrFun hc j
          · exact h j (not_lt.mp hj)
      simp only [heq]
    · rw [if_neg h, if_neg]
      · simp
      · rintro rfl; exact h fun _ _ => rfl
  have hsupp_slot : ∀ (ln : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k))
      (A : CMatrix (TC.Dat k)),
      LC.SuppLE (s : ℕ) ((1 : CMatrix (LC.Ref k)) ⊗ₖ (TC.Lens.pi s ln).op A) := by
    intro ln A r₁ r₂ κ₁ κ₂
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, LAppMarkWAAux.lens_pi_op_apply]
    have hself₁ : LC.cutEnv ((s : ℕ) + 1) κ₁ s = κ₁ s := by simp [LC.cutEnv_apply]
    have hself₂ : LC.cutEnv ((s : ℕ) + 1) κ₂ s = κ₂ s := by simp [LC.cutEnv_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [if_true]
      by_cases hge : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
      · rw [if_pos hge]
        have hupd : (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) ↔
            (∀ j : Fin P.L, j ≠ s →
              LC.cutEnv ((s : ℕ) + 1) κ₁ j = LC.cutEnv ((s : ℕ) + 1) κ₂ j) := by
          constructor
          · intro h j hj; simp only [LC.cutEnv_apply]; split_ifs
            · exact h j hj
            · rfl
          · intro h j hj
            by_cases hlt : (j : ℕ) < (s : ℕ) + 1
            · simpa [LC.cutEnv_apply, hlt] using h j hj
            · exact hge j (not_lt.mp hlt)
        simp only [hupd, hself₁, hself₂]
      · rw [if_neg hge]
        have hne : ¬ (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) := fun hall =>
          hge fun j hj => hall j fun he => by subst he; omega
        rw [if_neg hne]; simp
    · simp [hr]
  have hsupp_in : ∀ A, LC.SuppLE (s : ℕ) (ℛ.op1 (.slotIn s) A) := fun A => by
    rw [show ℛ.op1 (.slotIn s) A = _ from TC.Regs.refEnv_op1_slotIn _ _ s A]
    exact hsupp_slot _ A
  have hsupp_out : ∀ A, LC.SuppLE (s : ℕ) (ℛ.op1 (.slotOut s) A) := fun A => by
    rw [show ℛ.op1 (.slotOut s) A = _ from TC.Regs.refEnv_op1_slotOut _ _ s A]
    exact hsupp_slot _ A
  have hsupp_J : LC.SuppLE (s : ℕ) (Ji ℛ des P.pattern a s r .ref) := by
    rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
    exact (LC.SuppLT.sum _ fun H _ => (hsupp_op1_ref _).mul (hsupp_in _)).smul _
  unfold markBW_r
  split_ifs
  · exact ((hsign.mul hsupp_J).mul (hsupp_out _)).smul _
  · exact LC.suppLT_zero _

/-- After cancelling the sample measurement on slots `j > s`, `markBW s` acts only on `Ref` and
slots `j ≤ s`. -/
theorem suppLE_markBW (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    LC.SuppLE (s : ℕ) (markBW P des a L s) := by
  unfold markBW
  split_ifs
  · have hpart :
        ∑ r : SampleSeq P.L des,
            (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r =
          ∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
              (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨fun j => if (j : ℕ) < (s : ℕ) + 1 then r j else none, ?_, ?_⟩
        · simp only [prefixSeqs, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; exact if_neg (not_lt.mpr hj)
        · intro j hj; exact (if_pos hj).symm
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r h₁ h₂
        apply hne
        have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        have hr₁p := (Finset.mem_filter.mp hr₁).2
        have hr₂p := (Finset.mem_filter.mp hr₂).2
        funext j
        by_cases hj : (j : ℕ) < (s : ℕ) + 1
        · exact (h₁' j hj).symm.trans (h₂' j hj)
        · exact (hr₁p j (not_lt.mp hj)).trans (hr₂p j (not_lt.mp hj)).symm
    rw [hpart]
    refine LC.SuppLT.sum _ fun r₀ _ => ?_
    have hconst :
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
          (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r =
        (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀)ᴴ * markBW_r P des a L s r₀ *
          devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀ := by
      calc _ = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
              (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r₀ * devOutRefEnv P.L des r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hdep : markBW_r P des a L s r = markBW_r P des a L s r₀ :=
              markBW_r_dependsBefore P des a L s r r₀ fun j hj =>
                (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
            rw [hdep]
        _ = _ := LAppMarkWAAux.sum_fiber_conj_devOutRefEnv des
              (suppLE_markBW_r P des a L s r₀) r₀
    rw [hconst]
    have hpref : LC.SuppLE (s : ℕ) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)
    exact (hpref.conjTranspose.mul (suppLE_markBW_r P des a L s r₀)).mul hpref
  · exact LC.suppLT_zero _

/-- Rewriting `markBW s` via the prefix sample measurement up to any `t > s`. -/
theorem markBW_eq_sum_prefix (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) {s : Fin P.L}
    {t : ℕ} (hst : (s : ℕ) < t) :
    markBW P des a L s =
      ∑ r ∈ prefixSeqs P.L des t,
        (devPrefixRefEnv P.L des t r)ᴴ * markBW_r P des a L s r * devPrefixRefEnv P.L des t r := by
  unfold markBW
  split_ifs with hs
  · have hpart :
        ∑ r : SampleSeq P.L des,
            (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r =
          ∑ r₀ ∈ prefixSeqs P.L des t,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
              (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨fun j => if (j : ℕ) < t then r j else none, ?_, ?_⟩
        · simp only [prefixSeqs, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; exact if_neg (not_lt.mpr hj)
        · intro j hj; exact (if_pos hj).symm
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r h₁ h₂
        apply hne
        have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        have hr₁p := (Finset.mem_filter.mp hr₁).2
        have hr₂p := (Finset.mem_filter.mp hr₂).2
        funext j
        by_cases hj : (j : ℕ) < t
        · exact (h₁' j hj).symm.trans (h₂' j hj)
        · exact (hr₁p j (not_lt.mp hj)).trans (hr₂p j (not_lt.mp hj)).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
            (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r * devOutRefEnv P.L des r
        = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
            (devOutRefEnv P.L des r)ᴴ * markBW_r P des a L s r₀ * devOutRefEnv P.L des r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hdep : markBW_r P des a L s r = markBW_r P des a L s r₀ :=
            markBW_r_dependsBefore P des a L s r r₀ fun j hj =>
              (Finset.mem_filter.mp hr).2 j (lt_trans hj hst)
          rw [hdep]
      _ = _ := LAppMarkWAAux.sum_fiber_conj_devOutRefEnv des
            ((suppLE_markBW_r P des a L s r₀).mono hst) r₀
  · symm
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [markBW_r, hs]

theorem BL_prefix_eq_sum_prefix (des : Design (TC.Dat k)) (a : ℝ) (t : ℕ) (L : LC.PIdx k) :
    BL_prefix P des a t L =
      ∑ r ∈ prefixSeqs P.L des t,
        (devPrefixRefEnv P.L des t r)ᴴ * BL_prefix_r P des a t L r *
          devPrefixRefEnv P.L des t r := by
  unfold BL_prefix BL_prefix_r
  have h1 : ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => (s : ℕ) < t),
      markBW P des a L s =
        ∑ r ∈ prefixSeqs P.L des t,
          (devPrefixRefEnv P.L des t r)ᴴ * markBW_r P des a L s r *
            devPrefixRefEnv P.L des t r := fun s hs =>
    markBW_eq_sum_prefix P des a L (Finset.mem_filter.mp hs).2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]

end Defs2

namespace LAppMarkWAAux

variable {k D : ℕ}

/-- Block-diagonal operator on `Omega` acting on the `.mark f u v` sector of slot `s` as
`w f * M (r, u) (r', u') * B v v'`, preserving `(x, m)`, `f`, and all slots `j ≠ s`. -/
def markOp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    (w : Fin 2 → ℂ) (M : CMatrix (LC.Ref k × TC.Dat k)) (B : CMatrix (TC.Dat k)) :
    CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω₁ ω₂ =>
    if ω₁.1 = ω₂.1 ∧ (∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j) then
      match ω₁.2.2 s, ω₂.2.2 s with
      | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
          if f₁ = f₂ then w f₁ * M (ω₁.2.1, u₁) (ω₂.2.1, u₂) * B v₁ v₂ else 0
      | _, _ => 0
    else 0

/-- Matrix on `Ref k × Dat k` representing `Ji` at slot `s` on the `(R, u_s)` registers of any
ordinary or mark label of box `A` (or `B`). -/
def JRefU {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (s : Fin L)
    (r : SampleSeq L des) : CMatrix (LC.Ref k × TC.Dat k) :=
  (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    (LC.refDataLens k).op (LC.pauli H) ⊗ₖ Ui des pat a s r (LC.pauli H)ᵀ

theorem JRefU_isHermitian {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (s : Fin L) (r : SampleSeq L des) : (JRefU des pat a s r).IsHermitian := by
  let ℛ := markW_refEnvRegs L k
  have hJH : (Ji ℛ des pat a s r .ref).IsHermitian :=
    sampleJ_isHermitian ℛ (by simp) (Cu_posDef des pat a s r).posSemidef.isHermitian
  -- Match entrywise on label `some (inl (.mark 0 u v))`
  show (JRefU des pat a s r)ᴴ = JRefU des pat a s r
  ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
  have hmatch : ∀ (r' r'' : LC.Ref k) (u' u'' : TC.Dat k),
      JRefU des pat a s r (r', u') (r'', u'') =
        Ji ℛ des pat a s r .ref
          (r', fun j => if j = s then some (Sum.inl (.mark 0 u' (fun _ => 0))) else none)
          (r'', fun j => if j = s then some (Sum.inl (.mark 0 u'' (fun _ => 0))) else none) := by
    intro r' r'' u' u''
    rw [Ji_eq_pauli_sum ℛ des pat a s r (by simp)]
    simp only [JRefU, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, TC.Regs.refEnv_op1_slotIn]
    congr 1
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [sum_prod_pair, Finset.sum_eq_single r'']
    · rw [Finset.sum_eq_single (fun j : Fin L => if j = s then some (Sum.inl (LC.Lab2.mark 0 u' (fun _ => 0))) else none)]
      · simp [slotInLens_op_apply, lab2_inField_option_op_apply]
        intro j hj; simp [hj]
      · intro κ _ hκ
        have : (fun j : Fin L => if j = s then some (Sum.inl (LC.Lab2.mark 0 u' (fun _ => 0))) else none) ≠ κ :=
          Ne.symm hκ
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r''' _ hr'''
      refine Finset.sum_eq_zero fun κ _ => ?_
      simp [Matrix.one_apply, hr''']
    · intro h; exact (h (Finset.mem_univ r'')).elim
  rw [Matrix.conjTranspose_apply, hmatch, hmatch, ← Matrix.conjTranspose_apply, hJH.eq]

/-- Entrywise characterization of `Ji` (for `ℛ_run` at `.ref`) on a mark label of `A`. -/
theorem Ji_run_apply_mark (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des)
    (ω₁ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
    (f : Fin 2) (u₁ v₁ : TC.Dat k) (h₁ : ω₁.2.2 s = some (Sum.inl (.mark f u₁ v₁))) :
    let ℛ_run := runRegs (k := k) P
    Ji ℛ_run des P.pattern a s r .ref ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ (∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j) then
        match ω₂.2.2 s with
        | some (Sum.inl (.mark f₂ u₂ v₂)) =>
            if f = f₂ ∧ v₁ = v₂ then JRefU des P.pattern a s r (ω₁.2.1, u₁) (ω₂.2.1, u₂) else 0
        | _ => 0
      else 0 := by
  intro ℛ_run
  rw [Ji_eq_pauli_sum ℛ_run des P.pattern a s r (by simp)]
  simp only [JRefU, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hmul : ∀ H : LC.PIdx k,
      (ℛ_run.op1 .ref (LC.pauli H) * ℛ_run.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))
        ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ (∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j) then
        match ω₂.2.2 s with
        | some (Sum.inl (.mark f₂ u₂ v₂)) =>
            if f = f₂ ∧ v₁ = v₂ then
              (LC.refDataLens k).op (LC.pauli H) ω₁.2.1 ω₂.2.1 *
                Ui des P.pattern a s r (LC.pauli H)ᵀ u₁ u₂
            else 0
        | _ => 0
      else 0 := by
    intro H
    rw [Matrix.mul_apply, sum_prod_pair]
    rw [Finset.sum_eq_single ω₁.1]
    · rw [sum_prod_pair, Finset.sum_eq_single ω₂.2.1]
      · rw [Finset.sum_eq_single ω₁.2.2]
        · simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
            TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.slotIn s ≠ .out),
            TC.Regs.refEnv_op1_ref, TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply,
            Matrix.one_apply, if_true, one_mul, mul_one, slotInLens_op_apply,
            lab2_inField_option_op_apply, h₁]
          by_cases hx : ω₁.1 = ω₂.1
          · rw [if_pos hx, one_mul, if_congr (and_iff_right hx) rfl rfl]
            by_cases he : ∀ j, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
            · rw [if_pos he, if_pos he]
              cases ω₂.2.2 s with
              | none => simp
              | some c => cases c with
                | inr _ => simp
                | inl l => cases l <;> simp
            · simp [he]
          · simp [hx]
        · intro κ _ hκ
          simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
            TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hκ,
            if_false, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun κ _ => ?_
        simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.slotIn s ≠ .out),
          TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply, Matrix.one_apply, hr', if_false,
          zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
        Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx', if_false, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmul]
  split_ifs with h1
  · cases ω₂.2.2 s with
    | none => simp
    | some c =>
      cases c with
      | inl l =>
        cases l with
        | mark f₂ u₂ v₂ =>
          dsimp only
          split_ifs <;> simp
        | _ => simp
      | inr _ => simp
  · simp

/-- Entrywise characterization of `Ji` (for `ℛ_run` at `.ref`) on an ordinary label of `A`. -/
theorem Ji_run_apply_ordA (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des)
    (ω₁ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
    (f : Fin 2) (u₁ v₁ : TC.Dat k) (h₁ : ω₁.2.2 s = some (Sum.inl (.ord f u₁ v₁))) :
    let ℛ_run := runRegs (k := k) P
    Ji ℛ_run des P.pattern a s r .ref ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ (∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j) then
        match ω₂.2.2 s with
        | some (Sum.inl (.ord f₂ u₂ v₂)) =>
            if f = f₂ ∧ v₁ = v₂ then JRefU des P.pattern a s r (ω₁.2.1, u₁) (ω₂.2.1, u₂) else 0
        | _ => 0
      else 0 := by
  intro ℛ_run
  rw [Ji_eq_pauli_sum ℛ_run des P.pattern a s r (by simp)]
  simp only [JRefU, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hmul : ∀ H : LC.PIdx k,
      (ℛ_run.op1 .ref (LC.pauli H) * ℛ_run.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ))
        ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ (∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j) then
        match ω₂.2.2 s with
        | some (Sum.inl (.ord f₂ u₂ v₂)) =>
            if f = f₂ ∧ v₁ = v₂ then
              (LC.refDataLens k).op (LC.pauli H) ω₁.2.1 ω₂.2.1 *
                Ui des P.pattern a s r (LC.pauli H)ᵀ u₁ u₂
            else 0
        | _ => 0
      else 0 := by
    intro H
    rw [Matrix.mul_apply, sum_prod_pair]
    rw [Finset.sum_eq_single ω₁.1]
    · rw [sum_prod_pair, Finset.sum_eq_single ω₂.2.1]
      · rw [Finset.sum_eq_single ω₁.2.2]
        · simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
            TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.slotIn s ≠ .out),
            TC.Regs.refEnv_op1_ref, TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply,
            Matrix.one_apply, if_true, one_mul, mul_one, slotInLens_op_apply,
            lab2_inField_option_op_apply, h₁]
          by_cases hx : ω₁.1 = ω₂.1
          · rw [if_pos hx, one_mul, if_congr (and_iff_right hx) rfl rfl]
            by_cases he : ∀ j, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
            · rw [if_pos he, if_pos he]
              cases ω₂.2.2 s with
              | none => simp
              | some c => cases c with
                | inr _ => simp
                | inl l => cases l <;> simp
            · simp [he]
          · simp [hx]
        · intro κ _ hκ
          simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
            TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hκ,
            if_false, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun κ _ => ?_
        simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.slotIn s ≠ .out),
          TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply, Matrix.one_apply, hr', if_false,
          zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [ℛ_run, runRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp : TC.Addr.ref ≠ .out),
        Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx', if_false, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmul]
  split_ifs with h1
  · cases ω₂.2.2 s with
    | none => simp
    | some c =>
      cases c with
      | inl l =>
        cases l with
        | ord f₂ u₂ v₂ => dsimp only; split_ifs <;> simp
        | _ => simp
      | inr _ => simp
  · simp

theorem liftRun_Ji_refEnv_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des) :
    LC.liftRun P (Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref) =
      Ji (runRegs (k := k) P) des P.pattern a s r .ref := by
  let ℛ := markW_refEnvRegs P.L k
  let ℛ_run := runRegs (k := k) P
  rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp),
    Ji_eq_pauli_sum ℛ_run des P.pattern a s r (by simp), LC.liftRun_smul]
  congr 1
  have hlift_sum : ∀ (t : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.liftRun P (∑ H ∈ t, X H) = ∑ H ∈ t, LC.liftRun P (X H) := by
    intro t X; classical
    induction t using Finset.induction_on with
    | empty => simp [LC.liftRun]
    | insert H t hH ih => rw [Finset.sum_insert hH, Finset.sum_insert hH, LC.liftRun_add, ih]
  rw [hlift_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [LC.liftRun_mul]
  congr 1
  · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _).symm
  · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _).symm

/-- Master slot inner product for any operator acting as `w_sign f * M(r, u) * B(v)` on the
`.mark f u v` sector of an `A`-slot `s`. -/
theorem mark_slot_mulVec_apply (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false)
    {h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh : ∀ ω, ω.2.2 s ≠ none → h ω = 0)
    (x : Fin D) (m : P.Mem) (r : LC.Ref k) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
    (f : Fin 2) (u v : TC.Dat k) :
    (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *ᵥ h)
      ((x, m), r, Function.update κ₀ s (some (Sum.inl (.mark f u v)))) =
    LC.amp2 k * (Real.sqrt p : ℂ) *
      ∑ h_in : Fin 2, ∑ d : TC.Dat k,
        (if x = S.lvl .bot (h_in + f) d then
          LC.gate2 θ.W (h_in + f) d v * h ((S.lvl .zero h_in u, m), r, Function.update κ₀ s none)
        else 0) := by
  rw [LC.slotOp_mulVec_apply]
  simp only [Function.update_self, Option.elim_some, TC.Protocol.slotKraus, hs,
    TC.Protocol.boxKraus_false_inl, LC.boxA2_tau_zero, TC.krausOf_stine, LC.branchA2, LC.flipWire,
    Function.update_idem, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc, Pi.one_apply, Matrix.mul_one]
  simp_rw [← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h_in _ => ?_
  have hterm : ∀ y : Fin D,
      S.coreOp (Matrix.single TC.Path.bot TC.Path.zero 1)
          (Matrix.single (h_in + f) h_in 1)
          (LC.gate2 θ.W (h_in + f) * Matrix.single v u 1) x y *
        h ((y, m), r, Function.update κ₀ s none) =
      if y = S.lvl .zero h_in u then
        ∑ d : TC.Dat k, if x = S.lvl .bot (h_in + f) d then
          LC.gate2 θ.W (h_in + f) d v * h ((S.lvl .zero h_in u, m), r, Function.update κ₀ s none)
        else 0
      else 0 := by
    intro y
    rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩
    · rcases S.lvl_or_unusedLvl x with ⟨px, hx, dx, rfl⟩ | ⟨jx, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
          Matrix.mul_apply, TC.Sectors.lvl_inj]
        by_cases hpy : py = .zero ∧ hy = h_in ∧ uy = u
        · rcases hpy with ⟨rfl, hy_eq, rfl⟩
          subst hy_eq
          simp only [and_self, if_true, true_and]
          by_cases hpx : px = .bot ∧ hx = hy + f
          · rcases hpx with ⟨rfl, rfl⟩
            simp only [and_self, if_true, one_mul, mul_one]
            rw [Finset.sum_eq_single v]
            · simp only [if_true, mul_one]
              rw [Finset.sum_eq_single dx]
              · simp
              · intro d _ hd; simp [hd.symm]
              · intro hd; exact (hd (Finset.mem_univ dx)).elim
            · intro v' _ hv'; simp [Ne.symm hv']
            · intro hv; exact (hv (Finset.mem_univ v)).elim
          · by_cases h1 : px = .bot
            · have h2 : hx ≠ hy + f := fun h2 => hpx ⟨h1, h2⟩
              simp [h1, h2, h2.symm]
            · simp [h1, Ne.symm h1]
        · have hne : ¬ (py = .zero ∧ hy = h_in ∧ uy = u) := hpy
          rw [if_neg hne]
          by_cases h1 : py = .zero
          · by_cases h2 : hy = h_in
            · have h3 : uy ≠ u := fun h3 => hne ⟨h1, h2, h3⟩
              simp [h1, h2, h3, Ne.symm h3]
            · simp [h1, h2, Ne.symm h2]
          · simp [h1, Ne.symm h1]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_left, (S.lvl_ne_unusedLvl _ _ _ _).symm]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right, (S.lvl_ne_unusedLvl _ _ _ _).symm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (S.lvl .zero h_in u)]
  · simp
  · intro y _ hy; simp [hy]
  · intro hy; exact (hy (Finset.mem_univ _)).elim

theorem mark_slot_out_inner_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false)
    (w_sign : Fin 2 → ℂ) (M : CMatrix (LC.Ref k × TC.Dat k)) (B : CMatrix (TC.Dat k))
    {h₁ h₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh₁ : ∀ ω, ω.2.2 s ≠ none → h₁ ω = 0)
    (hh₂ : ∀ ω, ω.2.2 s ≠ none → h₂ ω = 0) :
    let S_s := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    star (S_s *ᵥ h₁) ⬝ᵥ (markOp P s w_sign M B *ᵥ (S_s *ᵥ h₂)) =
      (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
        (∑ f : Fin 2, w_sign f) * B.trace *
        ∑ m : P.Mem,
          ∑ κ₀ ∈ Finset.univ.filter (fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => κ s = none),
            ∑ h_in : Fin 2, ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
              star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * M p₁ p₂ *
                h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) := by
  intro S_s
  let X := markOp P s w_sign M B
  change star (S_s *ᵥ h₁) ⬝ᵥ (X *ᵥ (S_s *ᵥ h₂)) = _
  let blankEnv := Finset.univ.filter fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => κ s = none
  have hsum_env : ∀ (F : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
      (hF : ∀ κ, (∀ f u v, κ s ≠ some (Sum.inl (.mark f u v))) → F κ = 0),
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), F κ =
        ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          F (Function.update κ₀ s (some (Sum.inl (.mark f u v)))) := by
    intro F hF
    let S_mark := Finset.univ.filter fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
      ∃ f u v, κ s = some (Sum.inl (.mark f u v))
    rw [← Finset.sum_subset (Finset.subset_univ S_mark)]
    · symm
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun q _ => Function.update q.1.1.1 s (some (Sum.inl (.mark q.1.1.2 q.1.2 q.2)))) ?_ ?_ ?_ ?_
      · intro q _
        simp only [S_mark, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q.1.1.2, q.1.2, q.2, Function.update_self ..⟩
      · intro q₁ h₁ q₂ h₂ he
        have hb₁ : q₁.1.1.1 s = none := by
          simp only [Finset.mem_sigma, blankEnv, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
          exact h₁.1.1.1
        have hb₂ : q₂.1.1.1 s = none := by
          simp only [Finset.mem_sigma, blankEnv, Finset.mem_filter, Finset.mem_univ, true_and] at h₂
          exact h₂.1.1.1
        have hs := congrFun he s
        simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq, LC.Lab2.mark.injEq] at hs
        have hκ : q₁.1.1.1 = q₂.1.1.1 := funext fun j => by
          by_cases hj : j = s
          · subst hj; rw [hb₁, hb₂]
          · simpa [hj] using congrFun he j
        rcases q₁ with ⟨⟨⟨κ₁, f₁⟩, u₁⟩, v₁⟩
        rcases q₂ with ⟨⟨⟨κ₂, f₂⟩, u₂⟩, v₂⟩
        dsimp only at hs hκ
        rcases hs with ⟨rfl, rfl, rfl⟩
        subst hκ; rfl
      · intro κ hκ
        simp only [S_mark, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        rcases hκ with ⟨f, u, v, hκs⟩
        refine ⟨⟨⟨⟨Function.update κ s none, f⟩, u⟩, v⟩, by simp [blankEnv], ?_⟩
        funext j
        by_cases hj : j = s
        · subst hj; simp [hκs]
        · simp [hj]
      · intro _ _; rfl
    · intro κ _ hκ
      simp only [S_mark, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      push Not at hκ; exact hF κ hκ
  -- Expand LHS over ((x, m), r₁, κ₁) and ((x₂, m₂), r₂, κ₂) without splitting LC.Ref k
  have hLHS :
      star (S_s *ᵥ h₁) ⬝ᵥ (X *ᵥ (S_s *ᵥ h₂)) =
        ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, w_sign f *
          ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
            M p₁ p₂ *
              ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ *
                ∑ x : Fin D,
                  star ((S_s *ᵥ h₁) ((x, m), p₁.1, Function.update κ₀ s (some (Sum.inl (.mark f p₁.2 v₁))))) *
                    (S_s *ᵥ h₂) ((x, m), p₂.1, Function.update κ₀ s (some (Sum.inl (.mark f p₂.2 v₂)))) := by
    have hstep : ∀ (x : Fin D) (m : P.Mem) (r₁ : LC.Ref k),
        ∑ κ₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          star ((S_s *ᵥ h₁) ((x, m), r₁, κ₁)) *
            ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              X ((x, m), r₁, κ₁) ω₂ * (S_s *ᵥ h₂) ω₂ =
        ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
          ∑ r₂ : LC.Ref k, ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
            w_sign f * M (r₁, u₁) (r₂, u₂) * B v₁ v₂ *
              (star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))) *
                (S_s *ᵥ h₂) ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂))))) := by
      intro x m r₁
      rw [hsum_env]
      · refine Finset.sum_congr rfl fun κ₀ hκ₀ => Finset.sum_congr rfl fun f _ =>
          Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        have hsum2 :
            ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                X ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁)))) ω₂ *
                  (S_s *ᵥ h₂) ω₂ =
              ∑ r₂ : LC.Ref k, ∑ κ₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                X ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))
                  ((x, m), r₂, κ₂) * (S_s *ᵥ h₂) ((x, m), r₂, κ₂) := by
          rw [sum_prod_pair, Finset.sum_eq_single (x, m)]
          · rw [sum_prod_pair]
          · intro xm _ hxm
            refine Finset.sum_eq_zero fun q _ => ?_
            simp [X, markOp, Ne.symm hxm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [hsum_env]
        · rw [Finset.mul_sum]
          rw [Finset.sum_eq_single κ₀]
          · rw [Finset.mul_sum, Finset.sum_eq_single f]
            · simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
              have hXval :
                  X ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))
                    ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂)))) =
                  w_sign f * M (r₁, u₁) (r₂, u₂) * B v₁ v₂ := by
                simp only [X, markOp, Matrix.of_apply, true_and, Function.update_self]
                rw [if_pos (fun j hj => by simp [hj]), if_true]
              rw [hXval]; ring
            · intro f₂ _ hf₂
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u₂ _ =>
                Finset.sum_eq_zero fun v₂ _ => ?_)
              simp [X, markOp, hf₂.symm]
            · intro h; exact (h (Finset.mem_univ f)).elim
          · intro κ₀' hκ₀' hne
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f₂ _ =>
              Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_)
            have hnot : ¬ (∀ j, j ≠ s →
                Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))) j =
                Function.update κ₀' s (some (Sum.inl (.mark f₂ u₂ v₂))) j) := by
              intro hall; apply hne; funext j
              by_cases hj : j = s
              · subst hj
                exact (Finset.mem_filter.mp hκ₀').2.trans (Finset.mem_filter.mp hκ₀).2.symm
              · simpa [hj] using (hall j hj).symm
            simp [X, markOp, hnot]
          · intro h; exact (h hκ₀).elim
        · intro κ₂ hκ₂
          have hz : X ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))
              ((x, m), r₂, κ₂) = 0 := by
            simp only [X, markOp, Matrix.of_apply, Function.update_self]
            split_ifs
            · cases h : κ₂ s with
              | none => rfl
              | some c => cases c with
                | inr _ => rfl
                | inl l => cases l with
                  | mark f₂ u₂ v₂ => exact absurd h (hκ₂ f₂ u₂ v₂)
                  | _ => rfl
            · rfl
          rw [hz, zero_mul]
      · intro κ₁ hκ₁
        have hz : ∀ ω₂, X ((x, m), r₁, κ₁) ω₂ = 0 := by
          intro ω₂; simp only [X, markOp, Matrix.of_apply]
          split_ifs
          · cases h : κ₁ s with
            | none => rfl
            | some c => cases c with
              | inr _ => rfl
              | inl l => cases l with
                | mark f₁ u₁ v₁ => exact absurd h (hκ₁ f₁ u₁ v₁)
                | _ => rfl
          · rfl
        simp_rw [hz, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [dotProduct, sum_prod_pair, sum_prod_pair]
    calc ∑ x, ∑ m, ∑ p, star ((S_s *ᵥ h₁) ((x, m), p)) * (X *ᵥ (S_s *ᵥ h₂)) ((x, m), p)
        = ∑ x, ∑ m, ∑ r₁, ∑ κ₁, star ((S_s *ᵥ h₁) ((x, m), r₁, κ₁)) *
            ∑ ω₂, X ((x, m), r₁, κ₁) ω₂ * (S_s *ᵥ h₂) ω₂ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
          rw [sum_prod_pair]; rfl
      _ = ∑ x, ∑ m, ∑ r₁, ∑ κ₀ ∈ blankEnv, ∑ f, ∑ u₁, ∑ v₁, ∑ r₂, ∑ u₂, ∑ v₂,
            w_sign f * M (r₁, u₁) (r₂, u₂) * B v₁ v₂ *
              (star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))) *
                (S_s *ᵥ h₂) ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂))))) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun r₁ _ => hstep x m r₁
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hrhs :
              ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, w_sign f *
                ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
                  M p₁ p₂ * ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ *
                    ∑ x : Fin D,
                      star ((S_s *ᵥ h₁) ((x, m), p₁.1, Function.update κ₀ s (some (Sum.inl (.mark f p₁.2 v₁))))) *
                        (S_s *ᵥ h₂) ((x, m), p₂.1, Function.update κ₀ s (some (Sum.inl (.mark f p₂.2 v₂)))) =
              ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ r₁, ∑ u₁, ∑ r₂, ∑ u₂, ∑ v₁, ∑ v₂, ∑ x,
                w_sign f * M (r₁, u₁) (r₂, u₂) * B v₁ v₂ *
                  (star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))) *
                    (S_s *ᵥ h₂) ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂))))) := by
            refine Finset.sum_congr rfl fun κ₀ _ => Finset.sum_congr rfl fun f _ => ?_
            rw [sum_prod_pair, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [sum_prod_pair, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrhs]
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun κ₀ _ => ?_
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  -- Inner sum over x contracts W_{h_in + f}
  have hinner : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      (f : Fin 2) (r₁ r₂ : LC.Ref k) (u₁ u₂ v₁ v₂ : TC.Dat k),
      ∑ x : Fin D,
          star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁))))) *
            (S_s *ᵥ h₂) ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂)))) =
        (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
          (if v₁ = v₂ then
            ∑ h_in : Fin 2,
              star (h₁ ((S.lvl .zero h_in u₁, m), r₁, Function.update κ₀ s none)) *
                h₂ ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)
          else 0) := by
    intro m κ₀ f r₁ r₂ u₁ u₂ v₁ v₂
    have hm1 : ∀ x, (S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v₁)))) = _ :=
      fun x => mark_slot_mulVec_apply P S p θ hs hh₁ x m r₁ κ₀ f u₁ v₁
    have hm2 : ∀ x, (S_s *ᵥ h₂) ((x, m), r₂, Function.update κ₀ s (some (Sum.inl (.mark f u₂ v₂)))) = _ :=
      fun x => mark_slot_mulVec_apply P S p θ hs hh₂ x m r₂ κ₀ f u₂ v₂
    simp_rw [hm1, hm2, star_mul']
    have hcoeff : ∀ (a b : ℂ),
        (star (Real.sqrt p : ℂ) * star (LC.amp2 k) * a) * (LC.amp2 k * (Real.sqrt p : ℂ) * b) =
          (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * (a * b) :=
      fun a b => by ring
    calc ∑ x : Fin D, _ =
          ∑ x : Fin D,
            (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              (star (∑ h₁', ∑ d₁, if x = S.lvl .bot (h₁' + f) d₁ then
                  LC.gate2 θ.W (h₁' + f) d₁ v₁ * h₁ ((S.lvl .zero h₁' u₁, m), r₁, Function.update κ₀ s none)
                else 0) *
              (∑ h₂', ∑ d₂, if x = S.lvl .bot (h₂' + f) d₂ then
                  LC.gate2 θ.W (h₂' + f) d₂ v₂ * h₂ ((S.lvl .zero h₂' u₂, m), r₂, Function.update κ₀ s none)
                else 0)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [show star (LC.amp2 k) * star (Real.sqrt p : ℂ) = star (Real.sqrt p : ℂ) * star (LC.amp2 k) by ring]
          exact hcoeff _ _
      _ = (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * _ := by
        rw [← Finset.mul_sum]; congr 1
        rw [S.sum_eq]
        have hunused : ∀ j : Fin (D - 6 * 2 ^ k),
            star (∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k,
              if S.unusedLvl j = S.lvl .bot (h₁' + f) d₁ then
                LC.gate2 θ.W (h₁' + f) d₁ v₁ * h₁ ((S.lvl .zero h₁' u₁, m), r₁, Function.update κ₀ s none)
              else 0) *
            (∑ h₂' : Fin 2, ∑ d₂ : TC.Dat k,
              if S.unusedLvl j = S.lvl .bot (h₂' + f) d₂ then
                LC.gate2 θ.W (h₂' + f) d₂ v₂ * h₂ ((S.lvl .zero h₂' u₂, m), r₂, Function.update κ₀ s none)
              else 0) = 0 := fun j => by simp [(S.lvl_ne_unusedLvl _ _ _ _).symm]
        simp_rw [hunused, Finset.sum_const_zero, add_zero]
        have hbot : ∀ (px : TC.Path) (hx : Fin 2) (dx : TC.Dat k),
            star (∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k,
              if S.lvl px hx dx = S.lvl .bot (h₁' + f) d₁ then
                LC.gate2 θ.W (h₁' + f) d₁ v₁ * h₁ ((S.lvl .zero h₁' u₁, m), r₁, Function.update κ₀ s none)
              else 0) *
            (∑ h₂' : Fin 2, ∑ d₂ : TC.Dat k,
              if S.lvl px hx dx = S.lvl .bot (h₂' + f) d₂ then
                LC.gate2 θ.W (h₂' + f) d₂ v₂ * h₂ ((S.lvl .zero h₂' u₂, m), r₂, Function.update κ₀ s none)
              else 0) =
            if px = .bot then
              star (LC.gate2 θ.W hx dx v₁ * h₁ ((S.lvl .zero (hx - f) u₁, m), r₁, Function.update κ₀ s none)) *
                (LC.gate2 θ.W hx dx v₂ * h₂ ((S.lvl .zero (hx - f) u₂, m), r₂, Function.update κ₀ s none))
            else 0 := by
          intro px hx dx
          by_cases hpx : px = .bot
          · subst hpx; rw [if_pos rfl]
            have hcol : ∀ (g : Fin 2 → TC.Dat k → ℂ),
                ∑ h' : Fin 2, ∑ d : TC.Dat k,
                  (if S.lvl .bot hx dx = S.lvl .bot (h' + f) d then g h' d else 0) =
                g (hx - f) dx := by
              intro g
              rw [Finset.sum_eq_single (hx - f)]
              · rw [Finset.sum_eq_single dx]
                · simp [sub_add_cancel]
                · intro d _ hd; simp [hd.symm]
                · intro hd; exact (hd (Finset.mem_univ dx)).elim
              · intro h' _ hh'
                refine Finset.sum_eq_zero fun d _ => ?_
                rw [if_neg]; rintro hEq
                exact fin2_ne_add_of_ne_sub hx f h' hh' (S.lvl_inj.mp hEq).2.1
              · intro hh; exact (hh (Finset.mem_univ _)).elim
            rw [hcol, hcol, sub_add_cancel]
          · rw [if_neg hpx]
            have h0 : ∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k,
                (if S.lvl px hx dx = S.lvl .bot (h₁' + f) d₁ then
                  LC.gate2 θ.W (h₁' + f) d₁ v₁ * h₁ ((S.lvl .zero h₁' u₁, m), r₁, Function.update κ₀ s none)
                else 0) = 0 :=
              Finset.sum_eq_zero fun h₁' _ => Finset.sum_eq_zero fun d₁ _ => by
                simp [TC.Sectors.lvl_inj, hpx]
            rw [h0, star_zero, zero_mul]
        simp_rw [hbot]
        rw [Finset.sum_eq_single TC.Path.bot]
        · simp only [if_true]
          have hsum_d : ∀ hx : Fin 2,
              ∑ dx : TC.Dat k,
                star (LC.gate2 θ.W hx dx v₁ * h₁ ((S.lvl .zero (hx - f) u₁, m), r₁, Function.update κ₀ s none)) *
                  (LC.gate2 θ.W hx dx v₂ * h₂ ((S.lvl .zero (hx - f) u₂, m), r₂, Function.update κ₀ s none)) =
              (if v₁ = v₂ then 1 else 0) *
                (star (h₁ ((S.lvl .zero (hx - f) u₁, m), r₁, Function.update κ₀ s none)) *
                  h₂ ((S.lvl .zero (hx - f) u₂, m), r₂, Function.update κ₀ s none)) := by
            intro hx
            have hW : ((LC.gate2 θ.W hx)ᴴ * LC.gate2 θ.W hx) v₁ v₂ = if v₁ = v₂ then 1 else 0 := by
              rw [LC.conjTranspose_gate2_mul, Matrix.one_apply]
            calc _ = (∑ dx : TC.Dat k, star (LC.gate2 θ.W hx dx v₁) * LC.gate2 θ.W hx dx v₂) *
                    (star (h₁ ((S.lvl .zero (hx - f) u₁, m), r₁, Function.update κ₀ s none)) *
                      h₂ ((S.lvl .zero (hx - f) u₂, m), r₂, Function.update κ₀ s none)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun dx _ => by rw [star_mul']; ring
              _ = ((LC.gate2 θ.W hx)ᴴ * LC.gate2 θ.W hx) v₁ v₂ * _ := by congr 1
              _ = _ := by rw [hW]
          simp_rw [hsum_d, ← Finset.mul_sum]
          split_ifs
          · simp only [one_mul]
            refine Finset.sum_bij (fun hx _ => hx - f) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => fin2_sub_right_inj a b f h)
              (fun b _ => ⟨b + f, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
          · simp
        · intro px _ hpx; simp [hpx]
        · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS]
  simp_rw [hinner]
  have htr : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      (f : Fin 2) (r₁ r₂ : LC.Ref k) (u₁ u₂ : TC.Dat k),
      κ₀ s = none →
      ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ *
        ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
          (if v₁ = v₂ then
            ∑ h_in : Fin 2,
              star (h₁ ((S.lvl .zero h_in u₁, m), r₁, Function.update κ₀ s none)) *
                h₂ ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)
          else 0)) =
        (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * B.trace *
          ∑ h_in : Fin 2,
            star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
              h₂ ((S.lvl .zero h_in u₂, m), r₂, κ₀) := by
    intro m κ₀ f r₁ r₂ u₁ u₂ hκ₀
    have hupd : Function.update κ₀ s none = κ₀ := by
      funext j; by_cases hj : j = s
      · subst hj; simp [hκ₀]
      · simp [hj]
    rw [hupd, Matrix.trace]
    calc ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ *
            ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              (if v₁ = v₂ then
                ∑ h_in : Fin 2,
                  star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                    h₂ ((S.lvl .zero h_in u₂, m), r₂, κ₀)
              else 0))
        = ∑ v₁ : TC.Dat k,
            ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              B v₁ v₁) *
            ∑ h_in : Fin 2,
              star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                h₂ ((S.lvl .zero h_in u₂, m), r₂, κ₀) := by
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_eq_single v₁]
          · simp only [if_true]; ring
          · intro v₂ _ hv₂; simp [Ne.symm hv₂]
          · intro h; exact (h (Finset.mem_univ v₁)).elim
      _ = (∑ v₁ : TC.Dat k,
            (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              B.diag v₁) *
            ∑ h_in : Fin 2,
              star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                h₂ ((S.lvl .zero h_in u₂, m), r₂, κ₀) := by
          rw [← Finset.sum_mul]; rfl
      _ = _ := by rw [← Finset.mul_sum]
  calc _ = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, w_sign f *
          ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
            M p₁ p₂ *
              ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                B.trace *
                ∑ h_in : Fin 2,
                  star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) *
                    h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ hκ₀ =>
          Finset.sum_congr rfl fun f _ => ?_
        congr 1; refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        congr 1; exact htr m κ₀ f p₁.1 p₂.1 p₁.2 p₂.2 (Finset.mem_filter.mp hκ₀).2
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ₀ _ => ?_
        calc ∑ f : Fin 2, w_sign f *
                ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
                  M p₁ p₂ *
                    ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                      B.trace *
                      ∑ h_in : Fin 2,
                        star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀))
            = (∑ f : Fin 2, w_sign f) *
                ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
                  M p₁ p₂ *
                    ((star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                      B.trace *
                      ∑ h_in : Fin 2,
                        star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) :=
                (Finset.sum_mul _ _ _).symm
          _ = (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                (∑ f : Fin 2, w_sign f) * B.trace *
                ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k, ∑ h_in : Fin 2,
                  star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * M p₁ p₂ *
                    h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
                  Finset.sum_congr rfl fun h_in _ => by rw [← Finset.mul_sum]; ring
          _ = _ := by
                congr 1
                calc ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k, ∑ h_in : Fin 2,
                        star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * M p₁ p₂ *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)
                    = ∑ p₁ : LC.Ref k × TC.Dat k, ∑ h_in : Fin 2, ∑ p₂ : LC.Ref k × TC.Dat k,
                        star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * M p₁ p₂ *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm

/-- Analog of `mark_slot_mulVec_apply` for the outward ordinary branch (output path `.one`). -/
theorem ordA_out_slot_mulVec_apply (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false)
    {h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh : ∀ ω, ω.2.2 s ≠ none → h ω = 0)
    (h_out : Fin 2) (d_out : TC.Dat k) (m : P.Mem) (r : LC.Ref k)
    (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (f : Fin 2) (u v : TC.Dat k) :
    (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *ᵥ h)
      ((S.lvl .one h_out d_out, m), r, Function.update κ₀ s (some (Sum.inl (.ord f u v)))) =
    LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
      ((LC.gate2 θ.G h_out)ᴴ d_out v *
        h ((S.lvl .zero (h_out - f) u, m), r, Function.update κ₀ s none)) := by
  rw [LC.slotOp_mulVec_apply]
  simp only [Function.update_self, Option.elim_some, TC.Protocol.slotKraus, hs,
    TC.Protocol.boxKraus_false_inl, LC.boxA2_tau_zero, TC.krausOf_stine, LC.branchA2, LC.flipWire,
    Function.update_idem, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  -- return piece lands on path `.zero`, vanishes at `.one`
  have hret : ∀ y : Fin D, ∑ i : Fin 2,
      S.coreOp (Matrix.single TC.Path.zero TC.Path.one 1)
        (Matrix.single (i + f) i 1)
        (LC.gate2 θ.U (i + f) * (Matrix.single u v 1 * (1 : Fin 2 → CMatrix (TC.Dat k)) i))
        (S.lvl .one h_out d_out) y *
      h ((y, m), r, Function.update κ₀ s none) = 0 := by
    intro y
    refine Finset.sum_eq_zero fun h_in _ => ?_
    rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩
    · simp [TC.Sectors.coreOp_apply_lvl_lvl]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
  simp_rw [hret, add_zero, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (S.lvl .zero (h_out - f) u)]
  · rw [Finset.sum_eq_single (h_out - f)]
    · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Pi.one_apply,
        Matrix.mul_apply, and_self, if_true, one_mul, mul_one, sub_add_cancel]
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    · intro h_in _ hh_in
      simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Pi.one_apply, Matrix.mul_one]
      have hne : h_out ≠ h_in + f := fin2_ne_add_of_ne_sub h_out f h_in hh_in
      simp [hne.symm]
    · intro hh; exact (hh (Finset.mem_univ _)).elim
  · intro y _ hy
    refine Finset.sum_eq_zero fun h_in _ => ?_
    rcases S.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨jy, rfl⟩
    · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Pi.one_apply, Matrix.mul_one]
      by_cases hpy : py = .zero ∧ hy' = h_in ∧ uy = u
      · rcases hpy with ⟨rfl, hy_eq, rfl⟩
        subst hy_eq
        by_cases hh_in : hy' = h_out - f
        · subst hh_in; exact absurd rfl hy
        · have hne : h_out ≠ hy' + f := fin2_ne_add_of_ne_sub h_out f hy' hh_in
          simp [Ne.symm hne]
      · by_cases h1 : py = .zero
        · by_cases h2 : hy' = h_in
          · have h3 : uy ≠ u := fun h3 => hpy ⟨h1, h2, h3⟩
            simp [h1, h2, h3]
          · simp [h1, Ne.symm h2]
        · simp [Ne.symm h1]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
  · intro h; exact (h (Finset.mem_univ _)).elim

end LAppMarkWAAux

section SlotLemmas

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- Since `𝒲 = TC.stine devOut` is an isometry, `𝒲ᴴ` is a contraction:
`‖∑_r (devOut r)ᴴ x_r‖² ≤ ∑_r ‖x_r‖²`. -/
theorem markW_devOut_conjTranspose_sum_mulVec_normSq_le (des : Design (TC.Dat k))
    (x : SampleSeq P.L des → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(∑ r : SampleSeq P.L des,
        (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ x r) ω‖ ^ 2 ≤
      ∑ r : SampleSeq P.L des, ∑ ω, ‖x r ω‖ ^ 2 :=
  LAppMarkWAAux.sum_normSq_conjTranspose_sum_mulVec_le Finset.univ
    (devOut P (LC.Ref k) (sampleDevice P.L des))
    (devOut_complete P (LC.Ref k) (sampleDevice P.L des)) x

/-- Prefix version of `markW_devOut_conjTranspose_sum_mulVec_normSq_le`:
`‖∑_{r ∈ prefixSeqs t} (devPrefix r)ᴴ x_r‖² ≤ ∑_{r ∈ prefixSeqs t} ‖x_r‖²`. -/
theorem devPrefix_conjTranspose_sum_mulVec_normSq_le (des : Design (TC.Dat k)) (t : ℕ)
    (x : SampleSeq P.L des → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(∑ r ∈ prefixSeqs P.L des t,
        LC.liftRun P (devPrefixRefEnv P.L des t r)ᴴ *ᵥ x r) ω‖ ^ 2 ≤
      ∑ r ∈ prefixSeqs P.L des t, ∑ ω, ‖x r ω‖ ^ 2 := by
  simp_rw [← LC.liftRun_conjTranspose]
  refine LAppMarkWAAux.sum_normSq_conjTranspose_sum_mulVec_le (prefixSeqs P.L des t)
    (fun r => LC.liftRun P (devPrefixRefEnv P.L des t r)) ?_ x
  have hsum :
      ∑ r ∈ prefixSeqs P.L des t,
          (LC.liftRun P (devPrefixRefEnv P.L des t r))ᴴ *
            LC.liftRun P (devPrefixRefEnv P.L des t r) =
        LC.liftRun P (∑ r ∈ prefixSeqs P.L des t,
          (devPrefixRefEnv P.L des t r)ᴴ * devPrefixRefEnv P.L des t r) := by
    have hlift_sum : ∀ (u : Finset (SampleSeq P.L des))
        (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        LC.liftRun P (∑ r ∈ u, X r) = ∑ r ∈ u, LC.liftRun P (X r) := by
      intro u X; classical
      induction u using Finset.induction_on with
      | empty => simp [LC.liftRun]
      | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.liftRun_add, ih]
    rw [hlift_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LC.liftRun_mul, LC.liftRun_conjTranspose]
  rw [hsum, LAppMarkWAAux.sum_prefixSeqs_devPrefixRefEnv_adj_mul, LC.liftRun_one]

/-- On mark labels, `regKraus des none` is the identity and `regKraus des (some _)` is `0`, so
`markBW_r s r` kills every sample record with `r s ≠ none`. -/
theorem markBW_r_mul_devOutRefEnv_eq_zero (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k)
    (s : Fin P.L) {r : SampleSeq P.L des} (hr : r s ≠ none) :
    markBW_r P des a L s r * devOutRefEnv P.L des r = 0 := by
  cases hsr : r s with
  | none => exact absurd hsr hr
  | some p =>
    rcases p with ⟨ku, kv⟩
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
    by_cases hmark : ∃ f u v, κ' s = some (Sum.inl (.mark f u v))
    · rcases hmark with ⟨f, u, v, hκ'⟩
      have hK0 : regKraus des (r s) (κ' s) (κ₂ s) = 0 := by
        rw [hsr, hκ']
        simp [regKraus, ordPart]
      have hdev : devOutRefEnv P.L des r (r', κ') (r₂, κ₂) = 0 := by
        simp only [devOutRefEnv, Matrix.kroneckerMap_apply, Matrix.of_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ s) hK0, mul_zero]
      rw [hdev, mul_zero]
    · push Not at hmark
      have hbw0 : markBW_r P des a L s r (r₁, κ₁) (r', κ') = 0 := by
        have hsign0 : (markBW_r P des a L s r)ᴴ (r', κ') (r₁, κ₁) = 0 := by
          rw [(markBW_r_isHermitian P des a L s r).eq]
          unfold markBW_r
          split_ifs
          · rw [Matrix.smul_apply, show LC.markSignAt (LC.Ref k) P.L k s *
                Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref *
                (markW_refEnvRegs P.L k).op1 (.slotOut s) (LC.pauli L)ᵀ =
                LC.markSignAt (LC.Ref k) P.L k s *
                (Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref *
                  (markW_refEnvRegs P.L k).op1 (.slotOut s) (LC.pauli L)ᵀ) from
                  Matrix.mul_assoc _ _ _,
              LC.markSignAt, Matrix.diagonal_mul]
            have h0 : (match κ' s with
                | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0) = 0 := by
              cases h : κ' s with
              | none => rfl
              | some c => cases c with
                | inl l => cases l with
                  | mark f u v => exact absurd h (hmark f u v)
                  | _ => rfl
                | inr _ => rfl
            simp [h0]
          · rfl
        have := congrArg star hsign0
        simpa [Matrix.conjTranspose_apply] using this
      rw [hbw0, zero_mul]


end SlotLemmas

namespace LAppMarkWAAux

variable {k D : ℕ}

theorem markOp_mul (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    (w₁ w₂ : Fin 2 → ℂ) (M₁ M₂ : CMatrix (LC.Ref k × TC.Dat k)) (B₁ B₂ : CMatrix (TC.Dat k)) :
    markOp P s w₁ M₁ B₁ * markOp P s w₂ M₂ B₂ =
      markOp P s (fun f => w₁ f * w₂ f) (M₁ * M₂) (B₁ * B₂) := by
  ext ω₁ ω₂
  rw [Matrix.mul_apply]
  have hRHS_eq :
      markOp P s (fun f => w₁ f * w₂ f) (M₁ * M₂) (B₁ * B₂) ω₁ ω₂ =
        if ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j then
          match ω₁.2.2 s, ω₂.2.2 s with
          | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
              if f₁ = f₂ then w₁ f₁ * w₂ f₁ * (M₁ * M₂) (ω₁.2.1, u₁) (ω₂.2.1, u₂) * (B₁ * B₂) v₁ v₂
              else 0
          | _, _ => 0
        else 0 := rfl
  rw [hRHS_eq]
  have hL_zero : ∀ ω',
      (∀ f u v, ω₁.2.2 s ≠ some (Sum.inl (.mark f u v))) →
      markOp P s w₁ M₁ B₁ ω₁ ω' = 0 := by
    intro ω' h; simp only [markOp, Matrix.of_apply]
    split_ifs
    · cases hs : ω₁.2.2 s with
      | none => rfl
      | some c => cases c with
        | inr _ => rfl
        | inl l => cases l with
          | mark f u v => exact absurd hs (h f u v)
          | _ => rfl
    · rfl
  have hR_zero : ∀ ω',
      (∀ f u v, ω₂.2.2 s ≠ some (Sum.inl (.mark f u v))) →
      markOp P s w₂ M₂ B₂ ω' ω₂ = 0 := by
    intro ω' h; simp only [markOp, Matrix.of_apply]
    split_ifs
    · have hmatch_none : ∀ (x : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
          (match x, ω₂.2.2 s with
            | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
                if f₁ = f₂ then w₂ f₁ * M₂ (ω'.2.1, u₁) (ω₂.2.1, u₂) * B₂ v₁ v₂ else 0
            | _, _ => 0) = 0 := by
        intro x
        cases x with
        | none => cases ω₂.2.2 s <;> rfl
        | some c₁ => cases c₁ with
          | inr _ => cases ω₂.2.2 s <;> rfl
          | inl l₁ => cases l₁ with
            | ord _ _ _ | bot | unused => cases ω₂.2.2 s <;> rfl
            | mark f₁ u₁ v₁ =>
              cases hs : ω₂.2.2 s with
              | none => rfl
              | some c₂ => cases c₂ with
                | inr _ => rfl
                | inl l₂ => cases l₂ with
                  | mark f₂ u₂ v₂ => exact absurd hs (h f₂ u₂ v₂)
                  | _ => rfl
      exact hmatch_none (ω'.2.2 s)
    · rfl
  by_cases hcond : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
  · rw [if_pos hcond]
    cases h₁s : ω₁.2.2 s with
    | none =>
      exact Finset.sum_eq_zero fun ω' _ => by
        rw [hL_zero ω' (by intro _ _ _; rw [h₁s]; simp), zero_mul]
    | some c₁ => cases c₁ with
      | inr _ =>
        exact Finset.sum_eq_zero fun ω' _ => by
          rw [hL_zero ω' (by intro _ _ _; rw [h₁s]; simp), zero_mul]
      | inl l₁ => cases l₁ with
        | ord _ _ _ | bot | unused =>
          exact Finset.sum_eq_zero fun ω' _ => by
            rw [hL_zero ω' (by intro _ _ _; rw [h₁s]; simp), zero_mul]
        | mark f₁ u₁ v₁ =>
          cases h₂s : ω₂.2.2 s with
          | none =>
            exact Finset.sum_eq_zero fun ω' _ => by
              rw [hR_zero ω' (by intro _ _ _; rw [h₂s]; simp), mul_zero]
          | some c₂ => cases c₂ with
            | inr _ =>
              exact Finset.sum_eq_zero fun ω' _ => by
                rw [hR_zero ω' (by intro _ _ _; rw [h₂s]; simp), mul_zero]
            | inl l₂ => cases l₂ with
              | ord _ _ _ | bot | unused =>
                exact Finset.sum_eq_zero fun ω' _ => by
                  rw [hR_zero ω' (by intro _ _ _; rw [h₂s]; simp), mul_zero]
              | mark f₂ u₂ v₂ =>
                by_cases hf : f₁ = f₂
                · subst hf
                  dsimp only; rw [if_pos rfl]
                  let emb : LC.Ref k × TC.Dat k × TC.Dat k →
                      LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) :=
                    fun q => (ω₁.1, q.1, Function.update ω₁.2.2 s (some (Sum.inl (.mark f₁ q.2.1 q.2.2))))
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
                  · rw [Finset.sum_image (fun a _ b _ hab => by
                      have hr : a.1 = b.1 := congrArg (fun ω => ω.2.1) hab
                      have hs := congrFun (congrArg (fun ω => ω.2.2) hab) s
                      simp only [emb, Function.update_self, Option.some.injEq, Sum.inl.injEq,
                        LC.Lab2.mark.injEq, true_and] at hs
                      rcases a with ⟨r₁, u₁', v₁'⟩; rcases b with ⟨r₂, u₂', v₂'⟩
                      dsimp only at hr hs; subst hr; rcases hs with ⟨rfl, rfl⟩; rfl)]
                    have hval : ∀ q : LC.Ref k × TC.Dat k × TC.Dat k,
                        markOp P s w₁ M₁ B₁ ω₁ (emb q) * markOp P s w₂ M₂ B₂ (emb q) ω₂ =
                          (w₁ f₁ * M₁ (ω₁.2.1, u₁) (q.1, q.2.1) * B₁ v₁ q.2.2) *
                            (w₂ f₁ * M₂ (q.1, q.2.1) (ω₂.2.1, u₂) * B₂ q.2.2 v₂) := by
                      intro q
                      have hc1 : ω₁.1 = (emb q).1 ∧ ∀ j, j ≠ s → ω₁.2.2 j = (emb q).2.2 j :=
                        ⟨rfl, fun j hj => by simp [emb, hj]⟩
                      have hc2 : (emb q).1 = ω₂.1 ∧ ∀ j, j ≠ s → (emb q).2.2 j = ω₂.2.2 j :=
                        ⟨hcond.1, fun j hj => by simpa [emb, hj] using hcond.2 j hj⟩
                      rw [markOp, markOp, Matrix.of_apply, Matrix.of_apply, if_pos hc1, if_pos hc2]
                      simp only [h₁s, h₂s, emb, Function.update_self, if_true]
                    simp_rw [hval]
                    rw [Fintype.sum_prod_type]
                    conv_lhs => arg 2; ext r'; rw [Fintype.sum_prod_type]
                    calc ∑ r' : LC.Ref k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
                            (w₁ f₁ * M₁ (ω₁.2.1, u₁) (r', u') * B₁ v₁ v') *
                              (w₂ f₁ * M₂ (r', u') (ω₂.2.1, u₂) * B₂ v' v₂)
                        = ∑ r' : LC.Ref k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
                            w₁ f₁ * w₂ f₁ * (M₁ (ω₁.2.1, u₁) (r', u') * M₂ (r', u') (ω₂.2.1, u₂)) *
                              (B₁ v₁ v' * B₂ v' v₂) :=
                          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun u' _ =>
                            Finset.sum_congr rfl fun v' _ => by ring
                      _ = w₁ f₁ * w₂ f₁ * (M₁ * M₂) (ω₁.2.1, u₁) (ω₂.2.1, u₂) * (B₁ * B₂) v₁ v₂ := by
                          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
                          symm
                          calc ∑ i : TC.Dat k, (w₁ f₁ * w₂ f₁ * ∑ j : LC.Ref k × TC.Dat k,
                                    M₁ (ω₁.2.1, u₁) j * M₂ j (ω₂.2.1, u₂)) * (B₁ v₁ i * B₂ i v₂)
                              = ∑ i : TC.Dat k, ∑ j : LC.Ref k × TC.Dat k,
                                  w₁ f₁ * w₂ f₁ * (M₁ (ω₁.2.1, u₁) j * M₂ j (ω₂.2.1, u₂)) * (B₁ v₁ i * B₂ i v₂) :=
                                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
                            _ = ∑ j : LC.Ref k × TC.Dat k, ∑ i : TC.Dat k,
                                  w₁ f₁ * w₂ f₁ * (M₁ (ω₁.2.1, u₁) j * M₂ j (ω₂.2.1, u₂)) * (B₁ v₁ i * B₂ i v₂) :=
                                Finset.sum_comm
                            _ = ∑ r' : LC.Ref k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
                                  w₁ f₁ * w₂ f₁ * (M₁ (ω₁.2.1, u₁) (r', u') * M₂ (r', u') (ω₂.2.1, u₂)) *
                                    (B₁ v₁ v' * B₂ v' v₂) :=
                                Fintype.sum_prod_type (fun j : LC.Ref k × TC.Dat k =>
                                  ∑ i : TC.Dat k, w₁ f₁ * w₂ f₁ * (M₁ (ω₁.2.1, u₁) j * M₂ j (ω₂.2.1, u₂)) *
                                    (B₁ v₁ i * B₂ i v₂))
                  · intro ω' _ hnot
                    by_cases hc1 : ω₁.1 = ω'.1 ∧ ∀ j, j ≠ s → ω₁.2.2 j = ω'.2.2 j
                    · cases hω's : ω'.2.2 s with
                      | none => simp [markOp, hc1, h₁s, hω's]
                      | some c' => cases c' with
                        | inr _ => simp [markOp, hc1, h₁s, hω's]
                        | inl l' => cases l' with
                          | ord _ _ _ | bot | unused => simp [markOp, hc1, h₁s, hω's]
                          | mark f' u' v' =>
                            by_cases hff : f₁ = f'
                            · subst hff
                              exfalso; apply hnot
                              refine Finset.mem_image.2 ⟨(ω'.2.1, u', v'), Finset.mem_univ _, ?_⟩
                              refine Prod.ext hc1.1 (Prod.ext rfl (funext fun j => ?_))
                              by_cases hj : j = s
                              · subst hj; simp [emb, hω's]
                              · simp [emb, hj, hc1.2 j hj]
                            · simp [markOp, hc1, h₁s, hω's, hff]
                    · simp [markOp, hc1]
                · dsimp only; rw [if_neg hf]
                  refine Finset.sum_eq_zero fun ω' _ => ?_
                  simp only [markOp, Matrix.of_apply, h₁s, h₂s]
                  split_ifs
                  · cases ω'.2.2 s with
                    | none => simp
                    | some c' => cases c' with
                      | inr _ => simp
                      | inl l' => cases l' with
                        | ord _ _ _ | bot | unused => simp
                        | mark f' u' v' =>
                          by_cases h1 : f₁ = f'
                          · subst h1; simp [hf]
                          · simp [h1]
                  · simp
                  · simp
                  · simp
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    by_cases h1 : ω₁.1 = ω'.1 ∧ ∀ j, j ≠ s → ω₁.2.2 j = ω'.2.2 j
    · have h2 : ¬ (ω'.1 = ω₂.1 ∧ ∀ j, j ≠ s → ω'.2.2 j = ω₂.2.2 j) :=
        fun h2 => hcond ⟨h1.1.trans h2.1, fun j hj => (h1.2 j hj).trans (h2.2 j hj)⟩
      simp only [markOp, Matrix.of_apply, h2, if_false, mul_zero]
    · simp only [markOp, Matrix.of_apply, h1, if_false, zero_mul]

theorem liftRun_markProjAt_mul_Ji_eq_markOp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des) :
    let ℛ_run := runRegs (k := k) P
    LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) * Ji ℛ_run des P.pattern a s r .ref =
      markOp P s (fun _ => 1) (JRefU des P.pattern a s r) 1 := by
  intro ℛ_run
  ext ω₁ ω₂
  rw [Matrix.mul_apply, sum_prod_pair]
  rw [Finset.sum_eq_single ω₁.1]
  · rw [sum_prod_pair, Finset.sum_eq_single ω₁.2.1]
    · rw [Finset.sum_eq_single ω₁.2.2]
      · simp only [LC.liftRun_apply, LC.markProjAt, Matrix.diagonal_apply, if_true, markOp,
          Matrix.of_apply]
        cases h₁s : ω₁.2.2 s with
        | none => simp [LC.isMarkReg]
        | some c₁ => cases c₁ with
          | inr _ => simp [LC.isMarkReg]
          | inl l₁ => cases l₁ with
            | ord _ _ _ | bot | unused => simp [LC.isMarkReg, LC.Lab2.isMark]
            | mark f₁ u₁ v₁ =>
              simp only [LC.isMarkReg, LC.Lab2.isMark, if_true, one_mul]
              rw [Ji_run_apply_mark P des a s r ω₁ ω₂ f₁ u₁ v₁ h₁s]
              split_ifs
              · cases ω₂.2.2 s with
                | none => simp
                | some c₂ => cases c₂ with
                  | inr _ => simp
                  | inl l₂ => cases l₂ with
                    | ord _ _ _ | bot | unused => simp
                    | mark f₂ u₂ v₂ =>
                      by_cases hf : f₁ = f₂ <;> by_cases hv : v₁ = v₂ <;>
                        simp [hf, hv, Matrix.one_apply]
              · rfl
      · intro κ _ hκ; simp [LC.liftRun_apply, LC.markProjAt, Matrix.diagonal_apply, Prod.ext_iff, Ne.symm hκ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r' _ hr'; refine Finset.sum_eq_zero fun κ _ => ?_
      simp [LC.liftRun_apply, LC.markProjAt, Matrix.diagonal_apply, Prod.ext_iff, Ne.symm hr']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x' _ hx'; refine Finset.sum_eq_zero fun q _ => ?_
    simp [LC.liftRun_apply, Ne.symm hx']
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem liftRun_markBW_r_eq_markOp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) {s : Fin P.L} (hs : P.pattern s = false)
    (r : SampleSeq P.L des) :
    LC.liftRun P (markBW_r P des a L s r) =
      (4 ^ k : ℂ)⁻¹ • markOp P s (fun f => (LC.flowSign f : ℂ))
        (JRefU des P.pattern a s r) (LC.pauli L)ᵀ := by
  let ℛ := markW_refEnvRegs P.L k
  let ℛ_run := runRegs (k := k) P
  have h1 : LC.liftRun P (LC.markSignAt (LC.Ref k) P.L k s) =
      markOp P s (fun f => (LC.flowSign f : ℂ)) 1 1 := by
    ext ω₁ ω₂
    simp only [LC.liftRun_apply, LC.markSignAt, Matrix.diagonal_apply, markOp, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hx : ω₁.1 = ω₂.1
    · rw [if_pos hx]
      simp only [hx, true_and]
      cases h₁s : ω₁.2.2 s with
      | none => simp
      | some c₁ => cases c₁ with
        | inr _ => simp
        | inl l₁ => cases l₁ with
          | ord _ _ _ | bot | unused => simp
          | mark f₁ u₁ v₁ =>
            by_cases he : ∀ j, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
            · rw [if_pos he]
              cases h₂s : ω₂.2.2 s with
              | none =>
                have hne : ω₁.2 ≠ ω₂.2 := fun h => by
                  have := congrFun (congrArg Prod.snd h) s; rw [h₁s, h₂s] at this; cases this
                rw [if_neg hne]
              | some c₂ => cases c₂ with
                | inr _ =>
                  have hne : ω₁.2 ≠ ω₂.2 := fun h => by
                    have := congrFun (congrArg Prod.snd h) s; rw [h₁s, h₂s] at this; cases this
                  rw [if_neg hne]
                | inl l₂ => cases l₂ with
                  | ord _ _ _ | bot | unused =>
                    have hne : ω₁.2 ≠ ω₂.2 := fun h => by
                      have := congrFun (congrArg Prod.snd h) s; rw [h₁s, h₂s] at this; cases this
                    rw [if_neg hne]
                  | mark f₂ u₂ v₂ =>
                    have hκiff : ω₁.2.2 = ω₂.2.2 ↔ f₁ = f₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
                      constructor
                      · intro h; have := congrFun h s; simp [h₁s, h₂s] at this; exact this
                      · rintro ⟨rfl, rfl, rfl⟩; funext j; by_cases hj : j = s
                        · subst hj; rw [h₁s, h₂s]
                        · exact he j hj
                    have hω2 : ω₁.2 = ω₂.2 ↔ ω₁.2.1 = ω₂.2.1 ∧ f₁ = f₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
                      rw [Prod.ext_iff, hκiff]
                    rw [if_congr hω2 rfl rfl]
                    by_cases hr : ω₁.2.1 = ω₂.2.1 <;> by_cases hf : f₁ = f₂ <;>
                      by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;>
                      simp only [hr, hf, hu, hv, and_self, and_false, false_and,
                        if_true, if_false, Prod.mk.injEq, mul_one, mul_zero, one_mul, zero_mul]
            · rw [if_neg he, if_neg (fun h => he fun j _ => congrFun (congrArg Prod.snd h) j)]
    · simp [hx]
  have h2 : LC.liftRun P (ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ) *
      LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) =
      markOp P s (fun _ => 1) 1 (LC.pauli L)ᵀ := by
    ext ω₁ ω₂
    rw [Matrix.mul_apply, sum_prod_pair]
    rw [Finset.sum_eq_single ω₂.1]
    · rw [sum_prod_pair, Finset.sum_eq_single ω₂.2.1]
      · rw [Finset.sum_eq_single ω₂.2.2]
        · simp only [LC.liftRun_apply, LC.markProjAt, Matrix.diagonal_apply, if_true, markOp,
            Matrix.of_apply, ℛ, markW_refEnvRegs, TC.Regs.refEnv_op1_slotOut,
            Matrix.kroneckerMap_apply, Matrix.one_apply, slotOutLens_op_apply,
            lab2_outField_option_op_apply]
          cases h₂s : ω₂.2.2 s with
          | none => simp [LC.isMarkReg]
          | some c₂ => cases c₂ with
            | inr _ => simp [LC.isMarkReg]
            | inl l₂ => cases l₂ with
              | ord _ _ _ | bot | unused => simp [LC.isMarkReg, LC.Lab2.isMark]
              | mark f₂ u₂ v₂ =>
                simp only [LC.isMarkReg, LC.Lab2.isMark, if_true, mul_one]
                by_cases hx : ω₁.1 = ω₂.1
                · rw [if_pos hx, if_congr (and_iff_right hx) rfl rfl]
                  by_cases he : ∀ j, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
                  · rw [if_pos he, if_pos he]
                    cases ω₁.2.2 s with
                    | none => simp
                    | some c₁ => cases c₁ with
                      | inr _ => simp
                      | inl l₁ => cases l₁ with
                        | ord _ _ _ | bot | unused => simp
                        | mark f₁ u₁ v₁ =>
                          by_cases hr : ω₁.2.1 = ω₂.2.1 <;> by_cases hf : f₁ = f₂ <;>
                            by_cases hu : u₁ = u₂ <;> simp [hr, hf, hu]
                  · rw [if_neg he, if_neg he]; simp
                · simp [hx]
        · intro κ _ hκ; simp [LC.liftRun_apply, LC.markProjAt, Prod.ext_iff, hκ]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r' _ hr'; refine Finset.sum_eq_zero fun κ _ => ?_
        simp [LC.liftRun_apply, LC.markProjAt, Prod.ext_iff, hr']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hx'; refine Finset.sum_eq_zero fun q _ => ?_
      simp [LC.liftRun_apply, hx']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hproj : LC.markSignAt (LC.Ref k) P.L k s =
      LC.markSignAt (LC.Ref k) P.L k s * LC.markProjAt (LC.Ref k) P.L k s := by
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    simp only [LC.markSignAt, LC.markProjAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : (r₁, κ₁) = (r₂, κ₂)
    · rw [if_pos h, if_pos h]
      have hms : ∀ o : Option (LC.Lab2 k ⊕ LC.Lab2 k),
          (match o with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0) =
          (match o with | some (Sum.inl (.mark f _ _)) => (LC.flowSign f : ℂ) | _ => 0) *
            (if LC.isMarkReg o = true then 1 else 0) := by
        intro o
        cases o with
        | none => simp [LC.isMarkReg]
        | some c => cases c with
          | inr _ => simp [LC.isMarkReg]
          | inl l => cases l <;> simp [LC.isMarkReg, LC.Lab2.isMark]
      exact hms (κ₁ s)
    · simp [h]
  have hcomm_out_opt : ∀ (o₁ o₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (B : CMatrix (TC.Dat k)),
      (if LC.isMarkReg o₁ = true then (1 : ℂ) else 0) *
        (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op B o₁ o₂ =
      (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op B o₁ o₂ *
        (if LC.isMarkReg o₂ = true then (1 : ℂ) else 0) := by
    intro o₁ o₂ B; rw [lab2_outField_option_op_apply]
    cases o₁ with
    | none => simp [LC.isMarkReg]
    | some c₁ => cases o₂ with
      | none => simp [LC.isMarkReg]
      | some c₂ =>
        cases c₁ <;> cases c₂ <;> try simp [LC.isMarkReg]
        all_goals rename_i l₁ l₂; cases l₁ <;> cases l₂ <;> simp [LC.isMarkReg, LC.Lab2.isMark]
  have hcomm_in_opt : ∀ (o₁ o₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (A : CMatrix (TC.Dat k)),
      (if LC.isMarkReg o₁ = true then (1 : ℂ) else 0) *
        (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A o₁ o₂ =
      (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A o₁ o₂ *
        (if LC.isMarkReg o₂ = true then (1 : ℂ) else 0) := by
    intro o₁ o₂ A; rw [lab2_inField_option_op_apply]
    cases o₁ with
    | none => simp [LC.isMarkReg]
    | some c₁ => cases o₂ with
      | none => simp [LC.isMarkReg]
      | some c₂ =>
        cases c₁ <;> cases c₂ <;> try simp [LC.isMarkReg]
        all_goals rename_i l₁ l₂; cases l₁ <;> cases l₂ <;> simp [LC.isMarkReg, LC.Lab2.isMark]
  have hcomm_p : Commute (LC.markProjAt (LC.Ref k) P.L k s) (ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ) := by
    show _ * _ = _ * _
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    simp only [LC.markProjAt, Matrix.diagonal_mul, Matrix.mul_diagonal, ℛ, markW_refEnvRegs,
      TC.Regs.refEnv_op1_slotOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
      slotOutLens_op_apply]
    by_cases hr : r₁ = r₂
    · subst hr; simp only [if_true, one_mul]
      by_cases he : ∀ j, j ≠ s → κ₁ j = κ₂ j
      · rw [if_pos he]; exact hcomm_out_opt (κ₁ s) (κ₂ s) _
      · rw [if_neg he]; simp
    · simp [hr]
  rw [markBW_r, if_pos hs, LC.liftRun_smul]
  congr 1
  have hrew : LC.markSignAt (LC.Ref k) P.L k s * Ji ℛ des P.pattern a s r .ref *
        ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ =
      (LC.markSignAt (LC.Ref k) P.L k s * LC.markProjAt (LC.Ref k) P.L k s) *
        (LC.markProjAt (LC.Ref k) P.L k s * Ji ℛ des P.pattern a s r .ref) *
        (ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ * LC.markProjAt (LC.Ref k) P.L k s) := by
    have hP2 : LC.markProjAt (LC.Ref k) P.L k s * LC.markProjAt (LC.Ref k) P.L k s =
        LC.markProjAt (LC.Ref k) P.L k s := by
      ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
      simp only [LC.markProjAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases h : (r₁, κ₁) = (r₂, κ₂)
      · rw [if_pos h, if_pos h]; split_ifs <;> simp
      · simp [h]
    have hcomm_sJ : Commute (LC.markProjAt (LC.Ref k) P.L k s) (Ji ℛ des P.pattern a s r .ref) := by
      rw [Ji_eq_pauli_sum ℛ des P.pattern a s r (by simp)]
      refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
      have h1 : Commute (LC.markProjAt (LC.Ref k) P.L k s) (ℛ.op1 .ref (LC.pauli H)) := by
        show _ * _ = _ * _; ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
        simp only [LC.markProjAt, Matrix.diagonal_mul, Matrix.mul_diagonal, ℛ, markW_refEnvRegs,
          TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hκ : κ₁ = κ₂
        · subst hκ; ring
        · simp [hκ]
      have h2 : Commute (LC.markProjAt (LC.Ref k) P.L k s)
          (ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) := by
        show _ * _ = _ * _; ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
        simp only [LC.markProjAt, Matrix.diagonal_mul, Matrix.mul_diagonal, ℛ, markW_refEnvRegs,
          TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply, Matrix.one_apply,
          slotInLens_op_apply]
        by_cases hr : r₁ = r₂
        · subst hr; simp only [if_true, one_mul]
          by_cases he : ∀ j, j ≠ s → κ₁ j = κ₂ j
          · rw [if_pos he]; exact hcomm_in_opt (κ₁ s) (κ₂ s) _
          · rw [if_neg he]; simp
        · simp [hr]
      exact h1.mul_right h2
    let Pm := LC.markProjAt (LC.Ref k) P.L k s
    let Sm := LC.markSignAt (LC.Ref k) P.L k s
    let Jm := Ji ℛ des P.pattern a s r .ref
    let Bm := ℛ.op1 (.slotOut s) (LC.pauli L)ᵀ
    show Sm * Jm * Bm = (Sm * Pm) * (Pm * Jm) * (Bm * Pm)
    have hP2' : Pm * Pm = Pm := hP2
    have hproj' : Sm = Sm * Pm := hproj
    have hcomm_sJ' : Pm * Jm = Jm * Pm := hcomm_sJ.eq
    have hcomm_p' : Pm * Bm = Bm * Pm := hcomm_p.eq
    calc Sm * Jm * Bm
        = Sm * Pm * Jm * Bm := by rw [← hproj']
      _ = Sm * (Pm * Pm * Pm) * Jm * Bm := by rw [hP2', hP2']
      _ = Sm * Pm * (Pm * (Pm * Jm)) * Bm := by simp only [Matrix.mul_assoc]
      _ = Sm * Pm * (Pm * (Jm * Pm)) * Bm := by rw [hcomm_sJ']
      _ = Sm * Pm * (Pm * Jm) * (Pm * Bm) := by simp only [Matrix.mul_assoc]
      _ = Sm * Pm * (Pm * Jm) * (Bm * Pm) := by rw [hcomm_p']
  rw [hrew, LC.liftRun_mul, LC.liftRun_mul, LC.liftRun_mul, ← LC.liftRun_mul, ← hproj, h1,
    LC.liftRun_mul, liftRun_Ji_refEnv_eq, liftRun_markProjAt_mul_Ji_eq_markOp, LC.liftRun_mul, h2,
    markOp_mul, markOp_mul]
  congr 1
  · funext f; simp
  · simp
  · simp

theorem markOp_eq_markProj_JiSq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (s : Fin P.L) (r : SampleSeq P.L des) :
    let ℛ_run := runRegs (k := k) P
    LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) * Ji ℛ_run des P.pattern a s r .ref ^ 2 =
      markOp P s (fun _ => 1) (JRefU des P.pattern a s r * JRefU des P.pattern a s r) 1 := by
  intro ℛ_run
  have hP2 : LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
      LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) =
      LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) := by
    rw [← LC.liftRun_mul]
    congr 1
    ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
    simp only [LC.markProjAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : (r₁, κ₁) = (r₂, κ₂)
    · rw [if_pos h, if_pos h]; split_ifs <;> simp
    · simp [h]
  have hcomm : Commute (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s))
      (Ji ℛ_run des P.pattern a s r .ref) := by
    rw [Ji_eq_pauli_sum ℛ_run des P.pattern a s r (by simp)]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    have h1 : Commute (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s))
        (ℛ_run.op1 .ref (LC.pauli H)) := by
      show _ * _ = _ * _
      rw [show ℛ_run.op1 .ref (LC.pauli H) =
        LC.liftRun P ((markW_refEnvRegs P.L k).op1 .ref (LC.pauli H)) from
          TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _]
      rw [← LC.liftRun_mul, ← LC.liftRun_mul]
      congr 1; ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
      simp only [LC.markProjAt, Matrix.diagonal_mul, Matrix.mul_diagonal, markW_refEnvRegs,
        TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hκ : κ₁ = κ₂
      · subst hκ; ring
      · simp [hκ]
    have h2 : Commute (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s))
        (ℛ_run.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) := by
      show _ * _ = _ * _
      rw [show ℛ_run.op1 (.slotIn s) _ =
        LC.liftRun P ((markW_refEnvRegs P.L k).op1 (.slotIn s) _) from
          TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _]
      rw [← LC.liftRun_mul, ← LC.liftRun_mul]
      congr 1; ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
      simp only [LC.markProjAt, Matrix.diagonal_mul, Matrix.mul_diagonal, markW_refEnvRegs,
        TC.Regs.refEnv_op1_slotIn, Matrix.kroneckerMap_apply, Matrix.one_apply,
        slotInLens_op_apply]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [if_true, one_mul]
        by_cases he : ∀ j, j ≠ s → κ₁ j = κ₂ j
        · rw [if_pos he, lab2_inField_option_op_apply]
          have hco : ∀ (o₁ o₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (A : CMatrix (TC.Dat k)),
              (if LC.isMarkReg o₁ = true then (1 : ℂ) else 0) *
                (match o₁, o₂ with
                | some (Sum.inl (.ord f₁ u₁ v₁)), some (Sum.inl (.ord f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inr (.ord f₁ u₁ v₁)), some (Sum.inr (.ord f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inr (.mark f₁ u₁ v₁)), some (Sum.inr (.mark f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | _, _ => 0) =
              (match o₁, o₂ with
                | some (Sum.inl (.ord f₁ u₁ v₁)), some (Sum.inl (.ord f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inl (.mark f₁ u₁ v₁)), some (Sum.inl (.mark f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inr (.ord f₁ u₁ v₁)), some (Sum.inr (.ord f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | some (Sum.inr (.mark f₁ u₁ v₁)), some (Sum.inr (.mark f₂ u₂ v₂)) =>
                    if f₁ = f₂ ∧ v₁ = v₂ then A u₁ u₂ else 0
                | _, _ => 0) * (if LC.isMarkReg o₂ = true then (1 : ℂ) else 0) := by
            intro o₁ o₂ A
            cases o₁ with
            | none => simp [LC.isMarkReg]
            | some c₁ => cases o₂ with
              | none => simp [LC.isMarkReg]
              | some c₂ =>
                cases c₁ <;> cases c₂ <;> try simp [LC.isMarkReg]
                all_goals rename_i l₁ l₂; cases l₁ <;> cases l₂ <;> simp [LC.isMarkReg, LC.Lab2.isMark]
          exact hco (κ₁ s) (κ₂ s) _
        · rw [if_neg he]; simp
      · simp [hr]
    exact h1.mul_right h2
  calc LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) * Ji ℛ_run des P.pattern a s r .ref ^ 2
      = (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
          LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s)) *
          (Ji ℛ_run des P.pattern a s r .ref * Ji ℛ_run des P.pattern a s r .ref) := by
          rw [hP2, sq]
    _ = (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) * Ji ℛ_run des P.pattern a s r .ref) *
          (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) * Ji ℛ_run des P.pattern a s r .ref) := by
          calc _ = LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                  (LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                    Ji ℛ_run des P.pattern a s r .ref) * Ji ℛ_run des P.pattern a s r .ref := by
                simp only [Matrix.mul_assoc]
            _ = LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                  (Ji ℛ_run des P.pattern a s r .ref *
                    LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s)) *
                  Ji ℛ_run des P.pattern a s r .ref := by rw [hcomm.eq]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = markOp P s (fun _ => 1) (JRefU des P.pattern a s r) 1 *
          markOp P s (fun _ => 1) (JRefU des P.pattern a s r) 1 := by
          rw [liftRun_markProjAt_mul_Ji_eq_markOp]
    _ = _ := by rw [markOp_mul]; simp

theorem sum_fiber_recHistory_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    {τ t : ℕ} (hτt : τ ≤ t) (r₀ : SampleSeq P.L des)
    {X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : LC.SuppLT τ X) :
    ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j),
        star (recHistory P des VA VB ψ r t) ⬝ᵥ
          (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r t) =
      star (recHistory P des VA VB ψ r₀ τ) ⬝ᵥ
        (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r₀ τ) := by
  have aux : ∀ (d t' : ℕ), t' - τ ≤ d → τ ≤ t' →
      ∑ r ∈ (prefixSeqs P.L des t').filter (fun r => ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j),
          star (recHistory P des VA VB ψ r t') ⬝ᵥ
            (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r t') =
        star (recHistory P des VA VB ψ r₀ τ) ⬝ᵥ
          (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r₀ τ) := by
    intro d
    induction d with
    | zero =>
      intro t' hd hle
      have heq : t' = τ := by omega
      rw [heq]
      let r₁ : SampleSeq P.L des := fun j => if (j : ℕ) < τ then r₀ j else none
      rw [Finset.sum_eq_single r₁]
      · have hc : recHistory P des VA VB ψ r₁ τ = recHistory P des VA VB ψ r₀ τ :=
          devHistory_congr P (sampleDevice P.L des) VA VB ψ fun j hj => by simp [r₁, hj]
        rw [hc]
      · intro r hr hne
        simp only [Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and] at hr
        exact absurd (funext fun j => by
          by_cases hj : (j : ℕ) < τ
          · simp [r₁, hj, hr.2 j hj]
          · simp [r₁, hj, hr.1 j (not_lt.mp hj)]) hne
      · intro h
        exact absurd (by
          simp only [Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
          exact ⟨fun j hj => by simp [r₁, not_lt.mpr hj], fun j hj => by simp [r₁, hj]⟩) h
    | succ d ih =>
      intro t' hd hle
      by_cases heq : t' = τ
      · rw [heq]; exact ih τ (by omega) le_rfl
      · have hlt : τ < t' := lt_of_le_of_ne hle (Ne.symm heq)
        let t0 := t' - 1
        have ht'eq : t' = t0 + 1 := by omega
        rw [ht'eq]
        by_cases hL : t0 < P.L
        · let j : Fin P.L := ⟨t0, hL⟩
          have hτj : τ ≤ (j : ℕ) := by change τ ≤ t0; omega
          -- Split sum over r ∈ filter (t0+1) by r' ∈ filter t0 and x = r j
          let F1 := (prefixSeqs P.L des (t0 + 1)).filter
            fun r => ∀ i : Fin P.L, (i : ℕ) < τ → r i = r₀ i
          let F0 := (prefixSeqs P.L des t0).filter
            fun r => ∀ i : Fin P.L, (i : ℕ) < τ → r i = r₀ i
          have hsplit :
              ∑ r ∈ F1, star (recHistory P des VA VB ψ r (t0 + 1)) ⬝ᵥ
                  (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r (t0 + 1)) =
                ∑ r' ∈ F0, ∑ x : SampleRec des,
                  star (recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) ⬝ᵥ
                    (LC.liftRun P X *ᵥ
                      recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) := by
            rw [← Finset.sum_product']
            symm
            refine Finset.sum_bij (fun p _ => Function.update p.1 j p.2) ?_ ?_ ?_ ?_
            · intro ⟨r', x⟩ hp
              simp only [Finset.mem_product, F0, F1, Finset.mem_filter, prefixSeqs,
                Finset.mem_univ, true_and] at hp ⊢
              refine ⟨fun i hi => ?_, fun i hi => ?_⟩
              · have hne : i ≠ j := fun h => by subst h; dsimp only [j] at hi; omega
                rw [Function.update_of_ne hne]; exact hp.1.1 i (by omega)
              · have hne : i ≠ j := fun h => by subst h; omega
                rw [Function.update_of_ne hne]; exact hp.1.2 i hi
            · intro ⟨r₁, x₁⟩ h₁ ⟨r₂, x₂⟩ h₂ he
              have hx : x₁ = x₂ := by
                have := congrFun he j; simpa [Function.update_self] using this
              have hr : r₁ = r₂ := funext fun i => by
                by_cases hij : i = j
                · subst hij
                  simp only [Finset.mem_product, F0, Finset.mem_filter, prefixSeqs,
                    Finset.mem_univ, true_and] at h₁ h₂
                  exact (h₁.1.1 j le_rfl).trans (h₂.1.1 j le_rfl).symm
                · have := congrFun he i; simpa [hij] using this
              exact Prod.ext hr hx
            · intro r hr
              simp only [F1, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and] at hr
              refine ⟨(Function.update r j none, r j), ?_, by simp [Function.update_eq_self]⟩
              simp only [Finset.mem_product, F0, Finset.mem_filter, prefixSeqs,
                Finset.mem_univ, true_and]
              refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, trivial⟩
              · by_cases hij : i = j
                · subst hij; simp
                · rw [Function.update_of_ne hij]
                  have : (i : ℕ) ≠ t0 := fun h => hij (Fin.ext h)
                  exact hr.1 i (by omega)
              · have hij : i ≠ j := fun h => by subst h; omega
                rw [Function.update_of_ne hij]; exact hr.2 i hi
            · intro _ _; rfl
          have hstep : ∀ r' ∈ F0,
              ∑ x : SampleRec des,
                  star (recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) ⬝ᵥ
                    (LC.liftRun P X *ᵥ
                      recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) =
                star (recHistory P des VA VB ψ r' t0) ⬝ᵥ
                  (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r' t0) := by
            intro r' _
            have hterm : ∀ x : SampleRec des,
                star (recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) ⬝ᵥ
                    (LC.liftRun P X *ᵥ
                      recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1)) =
                  star (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0) ⬝ᵥ
                    ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j
                        ((regKraus des x)ᴴ * regKraus des x) * LC.liftRun P X) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0)) := by
              intro x
              have hhist : recHistory P des VA VB ψ (Function.update r' j x) (t0 + 1) =
                  LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                    (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des x) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0)) := by
                show LC.historyWith P _ ψ (t0 + 1) = _
                rw [LC.historyWith_succ P _ ψ hL]
                have hprev : devHistory P (sampleDevice P.L des) VA VB ψ
                    (Function.update r' j x) t0 = recHistory P des VA VB ψ r' t0 :=
                  devHistory_congr P (sampleDevice P.L des) VA VB ψ fun i hi =>
                    Function.update_of_ne (fun he : i = j => by subst he; dsimp only [j] at hi; omega) x r'
                change LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                  (devSlot P (LC.Ref k) (sampleDevice P.L des) VA VB (Function.update r' j x) j *ᵥ
                    devHistory P (sampleDevice P.L des) VA VB ψ (Function.update r' j x) t0) = _
                rw [hprev]
                simp [devSlot, sampleDevice, Matrix.mulVec_mulVec]
              rw [hhist]
              have hmid : star (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                    (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des x) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0))) ⬝ᵥ
                  (LC.liftRun P X *ᵥ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                    (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des x) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0)))) =
                  star (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des x) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0)) ⬝ᵥ
                    (LC.liftRun P X *ᵥ (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j
                        (regKraus des x) *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r' t0))) := by
                rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                  Matrix.mulVec_mulVec]
                congr 1
                rw [show ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j)ᴴ * LC.liftRun P X) *ᵥ
                      (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                        ((envRegOp j (regKraus des x) * LC.slotOp P (LC.Ref k) VA VB j) *ᵥ
                          recHistory P des VA VB ψ r' t0)) =
                    LC.liftRun P X *ᵥ
                      ((envRegOp j (regKraus des x) * LC.slotOp P (LC.Ref k) VA VB j) *ᵥ
                        recHistory P des VA VB ψ r' t0) from by
                  rw [Matrix.mulVec_mulVec, LC.conjTranspose_midOp_mul_liftRun_mul_midOp P j X]]
              rw [hmid]
              have hcomm : Commute
                  (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des x))
                  (LC.liftRun P X) := by
                rw [liftRun_envProdRefEnv_single P j (regKraus des x)]
                have hc := commute_envProdRefEnv_ge_of_suppLT hX
                  (fun i => if i = j then regKraus des x else 1)
                  (fun i hi => if_neg fun he => by subst he; omega)
                show LC.liftRun P _ * LC.liftRun P _ = LC.liftRun P _ * LC.liftRun P _
                rw [← LC.liftRun_mul, ← LC.liftRun_mul, hc.eq]
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, envRegOp_conjTranspose]
              congr 1
              rw [Matrix.mul_assoc, hcomm.symm.eq, ← Matrix.mul_assoc, ← envRegOp_mul]
            simp_rw [hterm]
            rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← Finset.sum_mul, ← envRegOp_sum,
              regKraus_complete, envRegOp_one, Matrix.one_mul]
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec]
            have hsl : (LC.slotOp P (LC.Ref k) VA VB j)ᴴ * LC.liftRun P X *
                  LC.slotOp P (LC.Ref k) VA VB j =
                LC.liftRun P X * LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j := by
              rw [LC.slotOp_conjTranspose_mul_liftRun P VA VB hX hτj, Matrix.mul_assoc,
                LC.slotOp_adj_mul P VA VB hA hB j]
            rw [hsl, ← Matrix.mulVec_mulVec]
            have hbl : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
                recHistory P des VA VB ψ r' t0 = recHistory P des VA VB ψ r' t0 := by
              ext ω; rw [LC.blankProj_mulVec_apply]
              split_ifs with h
              · rfl
              · exact (recHistory_blank P des VA VB ψ r' j ω h).symm
            rw [hbl]
          rw [hsplit, Finset.sum_congr rfl hstep]
          exact ih t0 (by omega) (by omega)
        · -- P.L ≤ t0: no slot at t0, histories equal, filter sets equal
          have hge : P.L ≤ t0 := not_lt.mp hL
          have hF : (prefixSeqs P.L des (t0 + 1)).filter
                (fun r => ∀ i : Fin P.L, (i : ℕ) < τ → r i = r₀ i) =
              (prefixSeqs P.L des t0).filter
                (fun r => ∀ i : Fin P.L, (i : ℕ) < τ → r i = r₀ i) := by
            rw [prefixSeqs_of_le P.L des (by omega), prefixSeqs_of_le P.L des hge]
          rw [hF]
          have hcongr : ∀ r : SampleSeq P.L des,
              recHistory P des VA VB ψ r (t0 + 1) = recHistory P des VA VB ψ r t0 :=
            fun r => LC.historyWith_succ_of_le P _ ψ hge
          simp_rw [hcongr]
          exact ih t0 (by omega) (by omega)
  exact aux (t - τ) t le_rfl hτt

end LAppMarkWAAux

section SlotLemmas2

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))


/-- **Sign orthogonality at a marked slot `s`** (`[H19]` (1)): for any two vectors `h₁, h₂` blank
at slot `s` (an `A`-slot), `⟨S_s h₁, markBW_r s L r (S_s h₂)⟩ = 0` because the fair mark sign
`flowSign f` cancels against the `f`-independent Kraus product `K_{mark f u v}ᴴ K_{mark f u' v'}`. -/
theorem markSign_cancel_slot (S : TC.Sectors k D) (des : Design (TC.Dat k)) (a p : ℝ)
    (θ : LC.Theta2 k) (L : LC.PIdx k) {s : Fin P.L} (hs : P.pattern s = false)
    (r : SampleSeq P.L des)
    {h₁ h₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh₁ : ∀ ω, ω.2.2 s ≠ none → h₁ ω = 0)
    (hh₂ : ∀ ω, ω.2.2 s ≠ none → h₂ ω = 0) :
    let S_s := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    star (S_s *ᵥ h₁) ⬝ᵥ (LC.liftRun P (markBW_r P des a L s r) *ᵥ (S_s *ᵥ h₂)) = 0 := by
  intro S_s
  rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L hs r, Matrix.smul_mulVec, dotProduct_smul,
    LAppMarkWAAux.mark_slot_out_inner_eq P S p θ hs (fun f => (LC.flowSign f : ℂ))
      (LAppMarkWAAux.JRefU des P.pattern a s r) (LC.pauli L)ᵀ hh₁ hh₂]
  have hsum_sign : ∑ f : Fin 2, (LC.flowSign f : ℂ) = 0 := by
    rw [Fin.sum_univ_two]; simp [LC.flowSign]
  rw [hsum_sign]; simp

/-- **Pauli orthogonality across `L` at a marked slot `s`** (`[H19]` (5)): tracing out the fresh
Bell half `v_s` gives `Tr(L₂ L₁) = 2^k δ_{L₁, L₂}`, so summing `markBW_r s L r` over `L` yields an
exact diagonal sum in `L` with `markSignAt s` squared to `markProjAt s`. -/
theorem pauli_orth_slot_mark (S : TC.Sectors k D) (des : Design (TC.Dat k)) (a p : ℝ)
    (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false) (r : SampleSeq P.L des)
    (h : LC.PIdx k → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hh : ∀ L ω, ω.2.2 s ≠ none → h L ω = 0) :
    let S_s := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    let ℛ_run := LAppMarkWAAux.runRegs (k := k) P
    ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des a L s r) *ᵥ (S_s *ᵥ h L)) ω‖ ^ 2 =
      ((4 : ℝ) ^ k)⁻¹ ^ 2 * ∑ L : LC.PIdx k,
        (star (S_s *ᵥ h L) ⬝ᵥ
          ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
              Ji ℛ_run des P.pattern a s r .ref ^ 2) *ᵥ (S_s *ᵥ h L))).re := by
  intro S_s ℛ_run
  let J := LAppMarkWAAux.JRefU des P.pattern a s r
  have hL_eq :
      ((∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des a L s r) *ᵥ (S_s *ᵥ h L)) ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ L₁ : LC.PIdx k, ∑ L₂ : LC.PIdx k,
          star (S_s *ᵥ h L₁) ⬝ᵥ
            (((LC.liftRun P (markBW_r P des a L₁ s r))ᴴ *
                LC.liftRun P (markBW_r P des a L₂ s r)) *ᵥ (S_s *ᵥ h L₂)) := by
    rw [← LAppMarkWAAux.star_dotProduct_self, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun L₁ _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun L₂ _ => ?_
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hcross : ∀ L₁ L₂ : LC.PIdx k,
      star (S_s *ᵥ h L₁) ⬝ᵥ
          (((LC.liftRun P (markBW_r P des a L₁ s r))ᴴ *
              LC.liftRun P (markBW_r P des a L₂ s r)) *ᵥ (S_s *ᵥ h L₂)) =
        if L₁ = L₂ then
          (((4 : ℝ) ^ k)⁻¹ ^ 2 : ℝ) •
            (star (S_s *ᵥ h L₁) ⬝ᵥ
              ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                  Ji ℛ_run des P.pattern a s r .ref ^ 2) *ᵥ (S_s *ᵥ h L₁)))
        else 0 := by
    intro L₁ L₂
    rw [LC.liftRun_conjTranspose, (markBW_r_isHermitian P des a L₁ s r).eq,
      LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L₁ hs r,
      LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L₂ hs r,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, LAppMarkWAAux.markOp_mul,
      Matrix.smul_mulVec, dotProduct_smul,
      LAppMarkWAAux.mark_slot_out_inner_eq P S p θ hs (fun f => (LC.flowSign f : ℂ) * (LC.flowSign f : ℂ))
        (J * J) ((LC.pauli L₁)ᵀ * (LC.pauli L₂)ᵀ) (hh L₁) (hh L₂)]
    have htr : ((LC.pauli L₁)ᵀ * (LC.pauli L₂)ᵀ).trace =
        if L₁ = L₂ then (1 : CMatrix (TC.Dat k)).trace else 0 := by
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, LC.trace_pauli_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply, if_true, Finset.sum_const,
        Finset.card_univ, TC.card_dat, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      by_cases hL : L₁ = L₂
      · subst hL; simp
      · simp [hL, Ne.symm hL]
    rw [htr]
    by_cases hL : L₁ = L₂
    · subst hL
      have hf : (fun f : Fin 2 => (LC.flowSign f : ℂ) * (LC.flowSign f : ℂ)) = (fun _ => 1) := by
        funext f; exact_mod_cast LC.flowSign_mul_self f
      rw [if_pos rfl, if_pos rfl, hf, LAppMarkWAAux.markOp_eq_markProj_JiSq P des a s r,
        LAppMarkWAAux.mark_slot_out_inner_eq P S p θ hs (fun _ => 1)
          (J * J) 1 (hh L₁) (hh L₁)]
      have hsc : (4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹ = ((((4 : ℝ) ^ k)⁻¹ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsc, smul_eq_mul, Complex.real_smul]
    · simp [hL]
  have hre := congrArg Complex.re hL_eq
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  simp_rw [hcross]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L₁ _ => ?_
  rw [Complex.re_sum, Finset.sum_eq_single L₁]
  · simp only [if_true, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · intro L₂ _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ L₁)).elim

set_option maxHeartbeats 4000000 in
/-- **Mark-to-ordinary comparison at slot `s`** (`[H19]` (2)): for `0 ≤ p < 1` and any vector `h`
blank at an `A`-slot `s`, the expectation of `Π^mark_s J_s(R)²` after slot `s` is at most
`2 p / (1 - p)` times that of `o_s J_s(R)² o_s` after the tails coin `regKraus des none`. -/
theorem mark_le_ord_slot (S : TC.Sectors k D) (des : Design (TC.Dat k)) (a : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (θ : LC.Theta2 k) {s : Fin P.L}
    (hs : P.pattern s = false) (r : SampleSeq P.L des)
    {h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh : ∀ ω, ω.2.2 s ≠ none → h ω = 0) :
    let S_s := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    let ℛ_run := LAppMarkWAAux.runRegs (k := k) P
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none)
    (star (S_s *ᵥ h) ⬝ᵥ
        ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
            Ji ℛ_run des P.pattern a s r .ref ^ 2) *ᵥ (S_s *ᵥ h))).re ≤
      (2 * p / (1 - p)) *
        (star (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h))) ⬝ᵥ
          (Ji ℛ_run des P.pattern a s r .ref ^ 2 *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h))))).re := by
  intro S_s ℛ_run o_run K0
  let J := LAppMarkWAAux.JRefU des P.pattern a s r
  have hJH : Jᴴ = J := (LAppMarkWAAux.JRefU_isHermitian des P.pattern a s r).eq
  let blankEnv := Finset.univ.filter fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => κ s = none
  let Q : ℝ := ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ h_in : Fin 2,
    ∑ p₂ : LC.Ref k × TC.Dat k,
      ‖∑ p₁ : LC.Ref k × TC.Dat k, J p₂ p₁ * h ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)‖ ^ 2
  have hQ_eq : (Q : ℂ) = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ h_in : Fin 2,
      ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
        star (h ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * (J * J) p₁ p₂ *
          h ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) := by
    simp only [Q, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ _ =>
      Finset.sum_congr rfl fun h_in _ => ?_
    have hvec : ∀ (v : LC.Ref k × TC.Dat k → ℂ),
        ((∑ p₂, ‖(J *ᵥ v) p₂‖ ^ 2 : ℝ) : ℂ) =
          ∑ p₁, ∑ p₂, star (v p₁) * (J * J) p₁ p₂ * v p₂ := by
      intro v
      rw [← LAppMarkWAAux.star_dotProduct_self (J *ᵥ v), Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJH]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    simpa only [Matrix.mulVec, dotProduct, Complex.ofReal_sum] using
      hvec fun q => h ((S.lvl .zero h_in q.2, m), q.1, κ₀)
  have hamp : LC.amp2 k * LC.amp2 k = ((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ := by
    have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
    rw [LC.amp2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  have hLHS :
      (star (S_s *ᵥ h) ⬝ᵥ
          ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
              Ji ℛ_run des P.pattern a s r .ref ^ 2) *ᵥ (S_s *ᵥ h))).re = p * Q := by
    have h1 := LAppMarkWAAux.mark_slot_out_inner_eq P S p θ hs (fun _ => 1) (J * J) 1 hh hh
    rw [LAppMarkWAAux.markOp_eq_markProj_JiSq P des a s r]
    have hre := congrArg Complex.re h1
    rw [show star (LC.amp2 k) = LC.amp2 k by simp [LC.amp2], hamp,
      show star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0],
      show (∑ _f : Fin 2, (1 : ℂ)) = 2 by simp,
      show (1 : CMatrix (TC.Dat k)).trace = ((2 : ℝ) ^ k : ℂ) by
        simp [Matrix.trace], ← hQ_eq] at hre
    have hfac : ((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) * 2 * ((2 : ℝ) ^ k : ℂ) * (Q : ℂ) =
        ((p * Q : ℝ) : ℂ) := by
      have h2ne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
      push_cast; field_simp [h2ne]
    rw [hfac] at hre
    simpa using hre
  -- Compute RHS = ‖Ji * (o_run * K0 * S_s h)‖² ≥ sum over outward ordinary labels of box A
  let y := o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h))
  let z := Ji ℛ_run des P.pattern a s r .ref *ᵥ y
  have hJ_run_H : (Ji ℛ_run des P.pattern a s r .ref)ᴴ = Ji ℛ_run des P.pattern a s r .ref :=
    (sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern a s r).posSemidef.isHermitian).eq
  have hRHS_eq :
      (star y ⬝ᵥ (Ji ℛ_run des P.pattern a s r .ref ^ 2 *ᵥ y)).re = ∑ ω, ‖z ω‖ ^ 2 := by
    have : star y ⬝ᵥ (Ji ℛ_run des P.pattern a s r .ref ^ 2 *ᵥ y) = star z ⬝ᵥ z := by
      rw [sq, ← Matrix.mulVec_mulVec]
      conv_lhs => arg 2; arg 1; rw [← hJ_run_H]
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [this, LAppMarkWAAux.star_dotProduct_self]
    simp only [Complex.ofReal_re]
  have hoK : o_run * K0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run := by
    rw [show o_run * K0 = envRegOp s (ordPairOp false 1 * regKraus des none) from
      (envRegOp_mul s _ _).symm, ordPairOp_mul_regKraus_none, envRegOp_smul]
  -- Lower bound ∑ ω, ‖z ω‖² by restricting to ω = ((S.lvl .one h_out d_out, m), r', κ₀[s ↦ inl (ord f u v)])
  let I := Finset.univ.filter fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
    (∃ h_out d_out, ω.1.1 = S.lvl .one h_out d_out) ∧
    (∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v)))
  have hRHS_ge : ∑ ω ∈ I, ‖z ω‖ ^ 2 ≤ ∑ ω, ‖z ω‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => sq_nonneg _
  have hsum_I : ∑ ω ∈ I, ‖z ω‖ ^ 2 = ((1 - p) / 2) * Q := by
    have hbij :
        ∑ ω ∈ I, ‖z ω‖ ^ 2 =
          ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
            ∑ h_out : Fin 2, ∑ d_out : TC.Dat k, ∑ r' : LC.Ref k, ∑ u' : TC.Dat k,
              ‖z ((S.lvl .one h_out d_out, m), r',
                Function.update κ₀ s (some (Sum.inl (.ord f u' v))))‖ ^ 2 := by
      symm
      let dom := ((((((Finset.univ : Finset P.Mem) ×ˢ blankEnv) ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ
          (Finset.univ : Finset (TC.Dat k))) ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ
          (Finset.univ : Finset (TC.Dat k))) ×ˢ
          ((Finset.univ : Finset (LC.Ref k)) ×ˢ (Finset.univ : Finset (TC.Dat k)))
      calc _ = ∑ q ∈ dom,
                ‖z ((S.lvl .one q.1.1.2 q.1.2, q.1.1.1.1.1.1), q.2.1,
                  Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.ord q.1.1.1.1.2 q.2.2 q.1.1.1.2))))‖ ^ 2 := by
              simp only [dom, Finset.sum_product]
        _ = ∑ ω ∈ I, ‖z ω‖ ^ 2 := by
              refine Finset.sum_bij
                (fun q _ => ((S.lvl .one q.1.1.2 q.1.2, q.1.1.1.1.1.1), q.2.1,
                  Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.ord q.1.1.1.1.2 q.2.2 q.1.1.1.2)))))
                ?_ ?_ ?_ ?_
              · intro _ _; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
                exact ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩⟩
              · intro q₁ hq₁ q₂ hq₂ he
                have hx := S.lvl_inj.mp (congrArg (fun ω => ω.1.1) he)
                have hm := congrArg (fun ω => ω.1.2) he
                have hr := congrArg (fun ω => ω.2.1) he
                have hs := congrFun (congrArg (fun ω => ω.2.2) he) s
                simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq,
                  LC.Lab2.ord.injEq] at hs
                have hb₁ : q₁.1.1.1.1.1.2 s = none := by
                  simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_true] at hq₁
                  exact hq₁
                have hb₂ : q₂.1.1.1.1.1.2 s = none := by
                  simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_true] at hq₂
                  exact hq₂
                have hκ : q₁.1.1.1.1.1.2 = q₂.1.1.1.1.1.2 := funext fun j => by
                  by_cases hj : j = s
                  · subst hj; rw [hb₁, hb₂]
                  · simpa [hj] using congrFun (congrArg (fun ω => ω.2.2) he) j
                rcases q₁ with ⟨⟨⟨⟨⟨⟨m₁, κ₁⟩, f₁⟩, v₁⟩, h₁⟩, d₁⟩, ⟨r₁, u₁⟩⟩
                rcases q₂ with ⟨⟨⟨⟨⟨⟨m₂, κ₂⟩, f₂⟩, v₂⟩, h₂⟩, d₂⟩, ⟨r₂, u₂⟩⟩
                dsimp only at hx hm hr hs hκ
                subst hm; subst hr; subst hκ
                rcases hx with ⟨_, rfl, rfl⟩
                rcases hs with ⟨rfl, rfl, rfl⟩
                rfl
              · intro ω hω
                simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                rcases hω with ⟨⟨h_out, d_out, hωx⟩, ⟨f, u', v, hωs⟩⟩
                refine ⟨((((((ω.1.2, Function.update ω.2.2 s none), f), v), h_out), d_out), (ω.2.1, u')),
                  by simp [dom, blankEnv], ?_⟩
                refine Prod.ext (Prod.ext hωx.symm rfl) (Prod.ext rfl (funext fun j => ?_))
                by_cases hj : j = s
                · subst hj; simp [hωs]
                · simp [hj]
              · intro _ _; rfl
    have hz_eval : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
        (f : Fin 2) (v : TC.Dat k) (h_out : Fin 2) (d_out : TC.Dat k) (r' : LC.Ref k) (u' : TC.Dat k),
        κ₀ s = none →
        z ((S.lvl .one h_out d_out, m), r', Function.update κ₀ s (some (Sum.inl (.ord f u' v)))) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
            (LC.gate2 θ.G h_out)ᴴ d_out v *
            ∑ p₁ : LC.Ref k × TC.Dat k,
              J (r', u') p₁ * h ((S.lvl .zero (h_out - f) p₁.2, m), p₁.1, κ₀) := by
      intro m κ₀ f v h_out d_out r' u' hκ₀
      let ω := ((S.lvl .one h_out d_out, m), r', Function.update κ₀ s (some (Sum.inl (.ord f u' v))))
      change (Ji ℛ_run des P.pattern a s r .ref *ᵥ y) ω = _
      rw [Matrix.mulVec, dotProduct]
      let emb : LC.Ref k × TC.Dat k → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) :=
        fun p₁ => ((S.lvl .one h_out d_out, m), p₁.1, Function.update κ₀ s (some (Sum.inl (.ord f p₁.2 v))))
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun a _ b _ hab => by
          have hr : a.1 = b.1 := congrArg (fun q => q.2.1) hab
          have hs := congrFun (congrArg (fun q => q.2.2) hab) s
          simp only [emb, Function.update_self, Option.some.injEq, Sum.inl.injEq,
            LC.Lab2.ord.injEq, true_and, and_true] at hs
          exact Prod.ext hr hs)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [LAppMarkWAAux.Ji_run_apply_ordA P des a s r ω (emb p₁) f u' v (by simp [ω])]
        simp only [ω, emb, if_true, Function.update_self, and_self]
        rw [if_pos ⟨trivial, fun j hj => by simp [hj]⟩]
        have hy_val : y (emb p₁) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
            ((LC.gate2 θ.G h_out)ᴴ d_out v * h ((S.lvl .zero (h_out - f) p₁.2, m), p₁.1, κ₀)) := by
          rw [show y = (o_run * K0) *ᵥ (S_s *ᵥ h) from Matrix.mulVec_mulVec (S_s *ᵥ h) o_run K0]
          change ((o_run * K0) *ᵥ (S_s *ᵥ h)) (emb p₁) = _
          rw [hoK, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          have ho_eval : (o_run *ᵥ (S_s *ᵥ h)) (emb p₁) = (S_s *ᵥ h) (emb p₁) := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (emb p₁)]
            · simp [o_run, envRegOp_apply, ordPairOp_apply, emb, ordPart]
            · intro q _ hq
              simp only [o_run, envRegOp_apply, ordPairOp_apply, emb]
              by_cases hcond : (S.lvl .one h_out d_out, m) = q.1 ∧ p₁.1 = q.2.1 ∧
                  Function.update (Function.update κ₀ s (some (Sum.inl (.ord f p₁.2 v)))) s none =
                    Function.update q.2.2 s none
              · simp only [hcond, and_self, if_true, Function.update_self, ordPart_sideLab]
                cases hqs : q.2.2 s with
                | none => simp [ordPart]
                | some c => cases c with
                  | inr _ => cases ‹LC.Lab2 k› <;> simp [ordPart]
                  | inl l => cases l with
                    | mark _ _ _ | bot | unused => simp [ordPart]
                    | ord f' u₂ v₂ =>
                      simp only [ordPart]
                      by_cases he : f = f' ∧ p₁.2 = u₂ ∧ v = v₂
                      · rcases he with ⟨rfl, rfl, rfl⟩
                        exfalso; apply hq
                        refine Prod.ext hcond.1.symm (Prod.ext hcond.2.1.symm (funext fun j => ?_))
                        by_cases hj : j = s
                        · subst hj; simp [emb, hqs]
                        · have := congrFun hcond.2.2 j; simpa [emb, hj] using this.symm
                      · simp only [Matrix.one_apply, Prod.mk.injEq]
                        have hnot : ¬ (f = f' ∧ (p₁.2, v) = (u₂, v₂)) := by
                          rintro ⟨rfl, h1⟩; exact he ⟨rfl, (Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
                        split_ifs with hff hpair
                        · exact absurd ⟨hff.2.2, Prod.ext hpair.1 hpair.2⟩ hnot
                        · simp
                        · simp
              · rw [Function.update_idem, if_neg (by simpa only [Function.update_idem] using hcond), zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [ho_eval, LAppMarkWAAux.ordA_out_slot_mulVec_apply P S p θ hs hh]
          have hupd : Function.update κ₀ s none = κ₀ := funext fun j => by
            by_cases hj : j = s
            · subst hj; simp [hκ₀]
            · simp [hj]
          rw [hupd]; ring
        rw [hy_val]; ring
      · intro q _ hq
        rw [LAppMarkWAAux.Ji_run_apply_ordA P des a s r ω q f u' v (by simp [ω])]
        by_cases h1 : ω.1 = q.1 ∧ ∀ j, j ≠ s → ω.2.2 j = q.2.2 j
        · cases hqs : q.2.2 s with
          | none => simp [h1, hqs]
          | some c => cases c with
            | inr _ => simp [h1, hqs]
            | inl l => cases l with
              | mark _ _ _ | bot | unused => simp [h1, hqs]
              | ord f₂ u₂ v₂ =>
                by_cases hfv : f = f₂ ∧ v = v₂
                · rcases hfv with ⟨rfl, rfl⟩
                  exfalso; apply hq
                  refine Finset.mem_image.2 ⟨(q.2.1, u₂), Finset.mem_univ _, ?_⟩
                  refine Prod.ext h1.1 (Prod.ext rfl (funext fun j => ?_))
                  by_cases hj : j = s
                  · subst hj; simp [emb, hqs]
                  · simpa [emb, ω, hj] using h1.2 j hj
                · simp [h1, hqs, hfv]
        · simp [h1]
    rw [hbij]
    calc _ = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2,
              (((1 - p) / (4 * (2 : ℝ) ^ k)) *
                (∑ h_out : Fin 2, ∑ v : TC.Dat k, ∑ d_out : TC.Dat k,
                  ‖(LC.gate2 θ.G h_out)ᴴ d_out v‖ ^ 2 *
                  ∑ p₂ : LC.Ref k × TC.Dat k,
                    ‖∑ p₁ : LC.Ref k × TC.Dat k,
                      J p₂ p₁ * h ((S.lvl .zero (h_out - f) p₁.2, m), p₁.1, κ₀)‖ ^ 2)) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ hκ₀ =>
              Finset.sum_congr rfl fun f _ => ?_
            have hκ₀' : κ₀ s = none := (Finset.mem_filter.mp hκ₀).2
            have hc_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * LC.amp2 k * (Real.sqrt (1 - p) : ℂ)‖ ^ 2 =
                (1 - p) / (4 * (2 : ℝ) ^ k) := by
              rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                show ‖LC.amp2 k‖ = (Real.sqrt (2 * 2 ^ k))⁻¹ by
                  simp only [LC.amp2, norm_inv, Complex.norm_real,
                    Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
              rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
              ring
            have hnorm3 : ∀ x y : ℂ,
                ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * x * y‖ ^ 2 =
                  (1 - p) / (4 * (2 : ℝ) ^ k) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := fun x y => by
              rw [norm_mul, norm_mul, mul_pow, mul_pow, hc_sq]; ring
            simp_rw [hz_eval m κ₀ f _ _ _ _ _ hκ₀', hnorm3, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h_out _ =>
              Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun d_out _ => ?_
            rw [Fintype.sum_prod_type (f := fun p₂ : LC.Ref k × TC.Dat k =>
              ‖∑ p₁ : LC.Ref k × TC.Dat k, J p₂ p₁ * h ((S.lvl .zero (h_out - f) p₁.2, m), p₁.1, κ₀)‖ ^ 2)]
      _ = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2,
              (((1 - p) / 4) *
                ∑ h_in : Fin 2, ∑ p₂ : LC.Ref k × TC.Dat k,
                  ‖∑ p₁ : LC.Ref k × TC.Dat k,
                    J p₂ p₁ * h ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ _ =>
              Finset.sum_congr rfl fun f _ => ?_
            have hG_sum : ∀ h_out : Fin 2,
                ∑ v : TC.Dat k, ∑ d_out : TC.Dat k, ‖(LC.gate2 θ.G h_out)ᴴ d_out v‖ ^ 2 =
                  (2 : ℝ) ^ k := by
              intro h_out
              have hcol : ∀ v : TC.Dat k,
                  ∑ d_out : TC.Dat k, ‖(LC.gate2 θ.G h_out)ᴴ d_out v‖ ^ 2 = 1 := by
                intro v
                have hunit := congrFun (congrFun (LC.gate2_mul_conjTranspose θ.G h_out) v) v
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hunit
                have : ((∑ d_out : TC.Dat k, ‖(LC.gate2 θ.G h_out)ᴴ d_out v‖ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [← hunit, Complex.ofReal_sum]
                  refine Finset.sum_congr rfl fun d_out _ => ?_
                  simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
                    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj]
                exact_mod_cast this
              simp_rw [hcol]
              simp [TC.card_dat]
            simp_rw [← Finset.sum_mul, hG_sum]
            have hbij_h :
                ∑ h_out : Fin 2, (2 : ℝ) ^ k * ∑ p₂ : LC.Ref k × TC.Dat k,
                    ‖∑ p₁ : LC.Ref k × TC.Dat k,
                      J p₂ p₁ * h ((S.lvl .zero (h_out - f) p₁.2, m), p₁.1, κ₀)‖ ^ 2 =
                  (2 : ℝ) ^ k * ∑ h_in : Fin 2, ∑ p₂ : LC.Ref k × TC.Dat k,
                    ‖∑ p₁ : LC.Ref k × TC.Dat k,
                      J p₂ p₁ * h ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun h_out _ => h_out - f) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => LAppMarkWAAux.fin2_sub_right_inj a b f h)
                (fun b _ => ⟨b + f, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
            rw [hbij_h]
            have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2ne]
      _ = ((1 - p) / 2) * Q := by
            simp only [Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, ← Finset.mul_sum]
            ring
  rw [hLHS, hRHS_eq]
  have hfac : (2 * p / (1 - p)) * ((1 - p) / 2) = p := by
    have hne : 1 - p ≠ 0 := by linarith
    field_simp [hne]
  have hcoeff : 0 ≤ 2 * p / (1 - p) := div_nonneg (by linarith) (by linarith)
  calc p * Q = (2 * p / (1 - p)) * (((1 - p) / 2) * Q) := by rw [← mul_assoc, hfac]
    _ = (2 * p / (1 - p)) * ∑ ω ∈ I, ‖z ω‖ ^ 2 := by rw [hsum_I]
    _ ≤ (2 * p / (1 - p)) * ∑ ω, ‖z ω‖ ^ 2 := mul_le_mul_of_nonneg_left hRHS_ge hcoeff

end SlotLemmas2


/-! ### Prefix bound `BL_prefix_le` and output bound `outputW_le` (`[H19]` (1)–(4)) -/

section PrefixAndOutput

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k))

set_option maxHeartbeats 4000000 in
theorem sum_BL_prefix_r_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) (t : ℕ) (L : LC.PIdx k) :
    ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
        ‖(LC.liftRun P (BL_prefix_r P des HP.a t L r) *ᵥ
          recHistory P des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.basisInput S false) r t) ω‖ ^ 2 ≤
      (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  let ℛ_ref := markW_refEnvRegs P.L k
  let ℛ_run := LAppMarkWAAux.runRegs (k := k) P
  let ℛ_out := LC.outRegs P S
  let T : Finset (Fin P.L) := Finset.univ.filter fun s : Fin P.L => (s : ℕ) < t
  let T_A : Finset (Fin P.L) := T.filter fun s : Fin P.L => P.pattern s = false
  have hBL_TA : ∀ r, BL_prefix_r P des HP.a t L r = ∑ s ∈ T_A, markBW_r P des HP.a L s r := by
    intro r
    unfold BL_prefix_r
    rw [show T_A = T.filter (fun s => P.pattern s = false) from rfl, ← Finset.sum_filter_add_sum_filter_not T (fun s => P.pattern s = false)]
    have h0 : ∑ s ∈ T.filter (fun s => ¬ P.pattern s = false), markBW_r P des HP.a L s r = 0 :=
      Finset.sum_eq_zero fun s hs => by
        have ht : P.pattern s = true := by
          cases h : P.pattern s
          · exact absurd h (Finset.mem_filter.mp hs).2
          · rfl
        exact markBW_r_of_pattern_true P des HP.a L ht r
    rw [h0, add_zero]
  have hlift_sum : ∀ (u : Finset (Fin P.L))
      (X : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.liftRun P (∑ s ∈ u, X s) = ∑ s ∈ u, LC.liftRun P (X s) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.liftRun]
    | insert s u hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, LC.liftRun_add, ih]
  -- Helper: partition prefixSeqs t by prefix of length τ ≤ t
  have hpart_pref : ∀ (τ : ℕ) (hτ : τ ≤ t) (F : SampleSeq P.L des → ℂ),
      ∑ r ∈ prefixSeqs P.L des t, F r =
        ∑ r₀ ∈ prefixSeqs P.L des τ,
          ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j),
            F r := by
    intro τ hτ F
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
      constructor
      · intro hr
        refine ⟨fun j => if (j : ℕ) < τ then r j else none, fun j hj => if_neg (not_lt.mpr hj),
          hr, fun j hj => (if_pos hj).symm⟩
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro r h₁ h₂; apply hne
      have hp₁ := (Finset.mem_filter.mp hr₁).2
      have hp₂ := (Finset.mem_filter.mp hr₂).2
      have h₁' := (Finset.mem_filter.mp h₁).2
      have h₂' := (Finset.mem_filter.mp h₂).2
      funext j
      by_cases hj : (j : ℕ) < τ
      · exact (h₁' j hj).symm.trans (h₂' j hj)
      · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
  -- Helper: markBW_r s r kills recHistory r (s+1) when r s ≠ none
  have hkill_hist : ∀ (s : Fin P.L) (r : SampleSeq P.L des), r s ≠ none →
      LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r ((s : ℕ) + 1) = 0 := by
    intro s r hr
    have hhist : recHistory P des VA VB ψ r ((s : ℕ) + 1) =
        LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des (r s)) *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r s)) := by
      show LC.historyWith P _ ψ ((s : ℕ) + 1) = _
      rw [LC.historyWith_succ P _ ψ s.isLt]
      simp only [devSlot, sampleDevice, Matrix.mulVec_mulVec]; rfl
    rw [hhist, Matrix.mulVec_mulVec,
      show LC.liftRun P (markBW_r P des HP.a L s r) * LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s =
        LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s * LC.liftRun P (markBW_r P des HP.a L s r) from
          (LC.midOp_mul_liftRun P s _).symm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hzero : LC.liftRun P (markBW_r P des HP.a L s r) *
        envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des (r s)) = 0 := by
      rw [LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des (r s)), ← LC.liftRun_mul]
      have h0 : markBW_r P des HP.a L s r *
          LAppMarkWAAux.envProdRefEnv (fun i => if i = s then regKraus des (r s) else 1) = 0 := by
        cases hsr : r s with
        | none => exact absurd hsr hr
        | some pq =>
          ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
          by_cases hmark : ∃ f u v, κ' s = some (Sum.inl (.mark f u v))
          · rcases hmark with ⟨f, u, v, hκ'⟩
            have hK0 : regKraus des (r s) (κ' s) (κ₂ s) = 0 := by
              rw [hsr, hκ']; simp [regKraus, ordPart]
            have hprod0 : LAppMarkWAAux.envProdRefEnv
                (fun i => if i = s then regKraus des (r s) else 1) (r', κ') (r₂, κ₂) = 0 := by
              simp only [LAppMarkWAAux.envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.of_apply]
              rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [if_true]; exact hK0), mul_zero]
            rw [hsr] at hprod0; rw [hprod0, mul_zero]
          · push Not at hmark
            have hbw0 : markBW_r P des HP.a L s r (r₁, κ₁) (r', κ') = 0 := by
              have hsign0 : (markBW_r P des HP.a L s r)ᴴ (r', κ') (r₁, κ₁) = 0 := by
                rw [(markBW_r_isHermitian P des HP.a L s r).eq]
                unfold markBW_r; split_ifs
                · rw [Matrix.smul_apply, smul_eq_mul]
                  refine mul_eq_zero_of_right _ ?_
                  rw [Matrix.mul_assoc, LC.markSignAt, Matrix.diagonal_mul]
                  have h0s : LC.markSignAt (LC.Ref k) P.L k s (r', κ') (r', κ') = 0 := by
                    simp only [LC.markSignAt, Matrix.diagonal_apply, if_true]
                    try
                      cases h : κ' s with
                      | none => rfl
                      | some c => cases c with
                        | inr _ => rfl
                        | inl l => cases l with
                          | mark f u v => exact absurd h (hmark f u v)
                          | _ => rfl
                  simp only [LC.markSignAt, Matrix.diagonal_apply, if_true] at h0s
                  simp [h0s]
                · rfl
              simpa [Matrix.conjTranspose_apply] using congrArg star hsign0
            rw [hbw0, zero_mul]
      rw [h0, LC.liftRun_zero]
    rw [show (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s * LC.liftRun P (markBW_r P des HP.a L s r) *
        envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des (r s)) *
        LC.slotOp P (LC.Ref k) VA VB s) =
      LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *
        ((LC.liftRun P (markBW_r P des HP.a L s r) *
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des (r s))) *
          LC.slotOp P (LC.Ref k) VA VB s) by simp only [Matrix.mul_assoc],
      hzero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mulVec]
  -- Helper: cross terms s₁ < s₂ vanish
  have hcross_zero : ∀ s₁ ∈ T_A, ∀ s₂ ∈ T_A, (s₁ : ℕ) < (s₂ : ℕ) →
      ∑ r ∈ prefixSeqs P.L des t,
        star (LC.liftRun P (markBW_r P des HP.a L s₁ r) *ᵥ recHistory P des VA VB ψ r t) ⬝ᵥ
          (LC.liftRun P (markBW_r P des HP.a L s₂ r) *ᵥ recHistory P des VA VB ψ r t) = 0 := by
    intro s₁ _ s₂ hs₂ hlt
    have hs₂_lt : (s₂ : ℕ) < t := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).2
    have hs₂_A : P.pattern s₂ = false := (Finset.mem_filter.mp hs₂).2
    rw [hpart_pref ((s₂ : ℕ) + 1) hs₂_lt]
    refine Finset.sum_eq_zero fun r₀ _ => ?_
    let X := (markBW_r P des HP.a L s₁ r₀)ᴴ * markBW_r P des HP.a L s₂ r₀
    have hX : LC.SuppLT ((s₂ : ℕ) + 1) X :=
      ((suppLE_markBW_r P des HP.a L s₁ r₀).mono (by omega)).conjTranspose.mul
        (suppLE_markBW_r P des HP.a L s₂ r₀)
    have hrew : ∀ r ∈ (prefixSeqs P.L des t).filter
          (fun r => ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j),
        star (LC.liftRun P (markBW_r P des HP.a L s₁ r) *ᵥ recHistory P des VA VB ψ r t) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s₂ r) *ᵥ recHistory P des VA VB ψ r t) =
          star (recHistory P des VA VB ψ r t) ⬝ᵥ
            (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r t) := by
      intro r hr
      have hagree := (Finset.mem_filter.mp hr).2
      have h1 := markBW_r_dependsBefore P des HP.a L s₁ r r₀ fun j hj => hagree j (by omega)
      have h2 := markBW_r_dependsBefore P des HP.a L s₂ r r₀ fun j hj => hagree j (by omega)
      dsimp only at h1 h2
      rw [h1, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        LC.liftRun_conjTranspose, ← LC.liftRun_mul]
    rw [Finset.sum_congr rfl hrew,
      LAppMarkWAAux.sum_fiber_recHistory_eq P des VA VB hA hB ψ hs₂_lt r₀ hX]
    rw [LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    by_cases hr₀ : r₀ s₂ = none
    · have hhist : recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1) =
          LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) := by
        show LC.historyWith P _ ψ ((s₂ : ℕ) + 1) = _
        rw [LC.historyWith_succ P _ ψ s₂.isLt]
        simp only [devSlot, sampleDevice, hr₀, Matrix.mulVec_mulVec]; rfl
      rw [hhist]
      have hmid_cancel : ∀ (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          star (LC.liftRun P (markBW_r P des HP.a L s₁ r₀) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ v)) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s₂ r₀) *ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ v)) =
          star (LC.liftRun P (markBW_r P des HP.a L s₁ r₀) *ᵥ v) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s₂ r₀) *ᵥ v) := by
        intro v
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          ← LC.midOp_mul_liftRun P s₂, ← LC.midOp_mul_liftRun P s₂,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.midOp_isometry, Matrix.one_mulVec]
      rw [hmid_cancel]
      -- Pull regKraus des none out: commutes with markBW_r s₁, equals 1 on marks of markBW_r s₂
      let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none)
      have hK0_H : K0ᴴ = K0 := by
        rw [show K0ᴴ = envRegOp s₂ (regKraus des none)ᴴ from envRegOp_conjTranspose _ _]
        congr 1; ext c₁ c₂
        simp [regKraus, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : c₁ = c₂
        · subst h; simp; split_ifs <;> simp
        · simp [h, Ne.symm h]
      have hcomm1 : Commute (LC.liftRun P (markBW_r P des HP.a L s₁ r₀)) K0 := by
        change Commute _ (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none))
        rw [LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none)]
        have hc := LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT
          ((suppLE_markBW_r P des HP.a L s₁ r₀).mono (by omega : (s₁ : ℕ) + 1 ≤ (s₂ : ℕ)))
          (fun i => if i = s₂ then regKraus des none else 1)
          (fun i hi => if_neg fun he => by subst he; omega)
        show LC.liftRun P _ * LC.liftRun P _ = LC.liftRun P _ * LC.liftRun P _
        rw [← LC.liftRun_mul, ← LC.liftRun_mul, hc.symm.eq]
      have hK0_bw2 : K0 * LC.liftRun P (markBW_r P des HP.a L s₂ r₀) * K0 =
          LC.liftRun P (markBW_r P des HP.a L s₂ r₀) := by
        rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L hs₂_A r₀,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        ext ω₁ ω₂
        have hK0_eq : ∀ ω ω', K0 ω ω' =
            if ω = ω' then (if (ordPart (ω.2.2 s₂)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)
            else 0 := by
          intro ω ω'
          simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply]
          by_cases h : ω = ω'
          · subst h; simp
          · rw [if_neg h]
            by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
                Function.update ω.2.2 s₂ none = Function.update ω'.2.2 s₂ none
            · rw [if_pos h1]
              have hne : ω.2.2 s₂ ≠ ω'.2.2 s₂ := fun h2 => h <|
                Prod.ext (Prod.ext (congrArg Prod.fst h1.1) (congrArg Prod.snd h1.1))
                  (Prod.ext h1.2.1 (funext fun j => by
                    by_cases hj : j = s₂
                    · subst hj; exact h2
                    · simpa [hj] using congrFun h1.2.2 j))
              exact if_neg hne
            · exact if_neg h1
        have hK0_mark : ∀ ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            (∃ f u v, ω.2.2 s₂ = some (Sum.inl (LC.Lab2.mark f u v))) →
            (if (ordPart (ω.2.2 s₂)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) = 1 := by
          rintro ω ⟨f, u, v, h⟩; simp [h, ordPart]
        rw [Matrix.mul_apply, Finset.sum_eq_single ω₂]
        · rw [Matrix.mul_apply, Finset.sum_eq_single ω₁]
          · rw [hK0_eq ω₁ ω₁, hK0_eq ω₂ ω₂, if_pos rfl, if_pos rfl]
            simp only [LAppMarkWAAux.markOp, Matrix.of_apply]
            by_cases hc : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s₂ → ω₁.2.2 j = ω₂.2.2 j
            · rw [if_pos hc]
              cases h₁ : ω₁.2.2 s₂ with
              | none => simp
              | some c₁ => cases c₁ with
                | inr _ => simp
                | inl l₁ => cases l₁ with
                  | mark f₁ u₁ v₁ =>
                    cases h₂ : ω₂.2.2 s₂ with
                    | none => simp
                    | some c₂ => cases c₂ with
                      | inr _ => simp
                      | inl l₂ => cases l₂ with
                        | mark f₂ u₂ v₂ => simp [ordPart]
                        | _ => simp
                  | _ => simp
            · simp [hc]
          · intro ω' _ hω'; simp [hK0_eq ω₁ ω', Ne.symm hω']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro ω' _ hω'; simp [hK0_eq ω' ω₂, hω']
        · intro h; exact (h (Finset.mem_univ _)).elim
      calc star (LC.liftRun P (markBW_r P des HP.a L s₁ r₀) *ᵥ (K0 *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂))) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s₂ r₀) *ᵥ (K0 *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)))
          = star (LC.liftRun P (markBW_r P des HP.a L s₁ r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) ⬝ᵥ
            ((K0 * LC.liftRun P (markBW_r P des HP.a L s₂ r₀) * K0) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) := by
            rw [Matrix.mulVec_mulVec, hcomm1.eq, ← Matrix.mulVec_mulVec,
              Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, hK0_H]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
              (LC.liftRun P (markBW_r P des HP.a L s₁ r₀) *ᵥ recHistory P des VA VB ψ r₀ s₂)) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s₂ r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) := by
            rw [hK0_bw2, Matrix.mulVec_mulVec,
              LC.liftRun_mul_slotOp P VA VB ((suppLE_markBW_r P des HP.a L s₁ r₀).mono (by omega : (s₁ : ℕ) + 1 ≤ (s₂ : ℕ))) le_rfl,
              ← Matrix.mulVec_mulVec]
        _ = 0 := by
            refine markSign_cancel_slot P S des HP.a HP.p θ L hs₂_A r₀ ?_ ?_
            · intro ω hω
              rw [LC.liftRun_mulVec_apply]
              refine Finset.sum_eq_zero fun q' _ => ?_
              have hsupp := suppLE_markBW_r P des HP.a L s₁ r₀ ω.2.1 q'.1 ω.2.2 q'.2
              rw [hsupp]
              split_ifs with hge
              · have hq's : q'.2 s₂ = ω.2.2 s₂ := (hge s₂ (by omega)).symm
                rw [recHistory_blank P des VA VB ψ r₀ s₂ _ (by rwa [hq's]), mul_zero]
              · simp
            · intro ω hω; exact recHistory_blank P des VA VB ψ r₀ s₂ ω hω
    · rw [hkill_hist s₂ r₀ hr₀, dotProduct_zero]
  -- Expand ∑ r ∈ prefixSeqs t, ‖∑ s ∈ T_A, ...‖²
  have hexp :
      ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
          ‖(LC.liftRun P (BL_prefix_r P des HP.a t L r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 =
        ∑ s ∈ T_A, ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
          ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 := by
    have hc :
        ((∑ r ∈ prefixSeqs P.L des t, ∑ ω,
            ‖(LC.liftRun P (BL_prefix_r P des HP.a t L r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ s ∈ T_A, ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
            ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [← LAppMarkWAAux.star_dotProduct_self, hBL_TA, hlift_sum,
        Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single s₁]
      · rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun r _ => LAppMarkWAAux.star_dotProduct_self _
      · intro s₂ hs₂ hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hsw := hcross_zero s₂ hs₂ s₁ hs₁ hlt
          have := congrArg star hsw
          rw [star_zero, star_sum] at this
          rw [← this]
          refine Finset.sum_congr rfl fun r _ => by simp [dotProduct, mul_comm]
        · exact hcross_zero s₁ hs₁ s₂ hs₂ hgt
      · intro h; exact (h hs₁).elim
    exact_mod_cast hc
  -- Bound each diagonal term s ∈ T_A by mark_le_ord_slot + recFinal fiber
  have hdiag : ∀ s ∈ T_A,
      ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
          ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 ≤
        4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
    intro s hs
    have hs_lt : (s : ℕ) < t := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have hs_A : P.pattern s = false := (Finset.mem_filter.mp hs).2
    have hpart_r :
        ∑ r ∈ prefixSeqs P.L des t,
            ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 =
          ∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
            ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
              ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 := by
      have hc := hpart_pref ((s : ℕ) + 1) hs_lt (fun r =>
        ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ))
      exact_mod_cast hc
    rw [hpart_r]
    have hpref_sum :
        ∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
          ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
          star (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) ⬝ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (prefixSeqs P.L des ((s : ℕ) + 1)) (fun r₀ => r₀ s = none)]
      have h0 : ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => ¬ r₀ s = none),
          ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
        have hne : r₀ s ≠ none := (Finset.mem_filter.mp hr₀).2
        let X := (markBW_r P des HP.a L s r₀)ᴴ * markBW_r P des HP.a L s r₀
        have hX : LC.SuppLT ((s : ℕ) + 1) X :=
          (suppLE_markBW_r P des HP.a L s r₀).conjTranspose.mul (suppLE_markBW_r P des HP.a L s r₀)
        have hrew : ∀ r ∈ (prefixSeqs P.L des t).filter
              (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) =
              star (recHistory P des VA VB ψ r t) ⬝ᵥ (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r t) := by
          intro r hr
          rw [← LAppMarkWAAux.star_dotProduct_self,
            show markBW_r P des HP.a L s r = markBW_r P des HP.a L s r₀ from
              markBW_r_dependsBefore P des HP.a L s r r₀ fun j hj => (Finset.mem_filter.mp hr).2 j (by omega),
            Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            LC.liftRun_conjTranspose, ← LC.liftRun_mul]
        rw [Finset.sum_congr rfl hrew,
          LAppMarkWAAux.sum_fiber_recHistory_eq P des VA VB hA hB ψ hs_lt r₀ hX,
          LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hkill_hist s r₀ hne, dotProduct_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      have hr₀n : r₀ s = none := (Finset.mem_filter.mp hr₀).2
      let X := (markBW_r P des HP.a L s r₀)ᴴ * markBW_r P des HP.a L s r₀
      have hX : LC.SuppLT ((s : ℕ) + 1) X :=
        (suppLE_markBW_r P des HP.a L s r₀).conjTranspose.mul (suppLE_markBW_r P des HP.a L s r₀)
      have hrew : ∀ r ∈ (prefixSeqs P.L des t).filter
            (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
          ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ) =
            star (recHistory P des VA VB ψ r t) ⬝ᵥ (LC.liftRun P X *ᵥ recHistory P des VA VB ψ r t) := by
        intro r hr
        rw [← LAppMarkWAAux.star_dotProduct_self,
          show markBW_r P des HP.a L s r = markBW_r P des HP.a L s r₀ from
            markBW_r_dependsBefore P des HP.a L s r r₀ fun j hj => (Finset.mem_filter.mp hr).2 j (by omega),
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.liftRun_conjTranspose, ← LC.liftRun_mul]
      rw [Finset.sum_congr rfl hrew,
        LAppMarkWAAux.sum_fiber_recHistory_eq P des VA VB hA hB ψ hs_lt r₀ hX,
        LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      have hhist : recHistory P des VA VB ψ r₀ ((s : ℕ) + 1) =
          LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) := by
        show LC.historyWith P _ ψ ((s : ℕ) + 1) = _
        rw [LC.historyWith_succ P _ ψ s.isLt]
        simp [devSlot, sampleDevice, hr₀n, Matrix.mulVec_mulVec]; rfl
      have hcomm_y : LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ recHistory P des VA VB ψ r₀ ((s : ℕ) + 1) =
          LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
            (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))) := by
        rw [hhist, Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
      rw [hcomm_y]
      have hmid_norm : ∀ v,
          star (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v) ⬝ᵥ
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ v) = star v ⬝ᵥ v := fun v => by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.midOp_isometry, Matrix.one_mulVec]
      rw [hmid_norm]
      have hK0_id : LC.liftRun P (markBW_r P des HP.a L s r₀) *
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none) =
          LC.liftRun P (markBW_r P des HP.a L s r₀) := by
        rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L hs_A r₀, Matrix.smul_mul]
        congr 1; ext ω₁ ω₂
        rw [Matrix.mul_apply, Finset.sum_eq_single ω₂]
        · simp only [envRegOp_apply, regKraus, Matrix.diagonal_apply,
            LAppMarkWAAux.markOp, Matrix.of_apply]
          by_cases h1 : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
          · rw [if_pos h1, if_true]
            cases ω₁.2.2 s with
            | none => simp
            | some c₁ => cases c₁ with
              | inr _ => simp
              | inl l₁ => cases l₁ with
                | mark _ _ _ =>
                  cases ω₂.2.2 s with
                  | none => simp
                  | some c₂ => cases c₂ with
                    | inr _ => simp
                    | inl l₂ => cases l₂ with
                      | mark _ _ _ => simp [ordPart]
                      | _ => simp
                | _ => simp
          · rw [if_neg h1, zero_mul]
        · intro ω' _ hω'
          have : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none) ω' ω₂ = 0 := by
            simp only [envRegOp_apply, regKraus, Matrix.diagonal_apply]
            by_cases h1 : ω'.1 = ω₂.1 ∧ ω'.2.1 = ω₂.2.1 ∧
                Function.update ω'.2.2 s none = Function.update ω₂.2.2 s none
            · rw [if_pos h1]
              have hne : ω'.2.2 s ≠ ω₂.2.2 s := fun he => hω' <|
                Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => by
                  by_cases hj : j = s
                  · subst hj; exact he
                  · have := congrFun h1.2.2 j; simpa [hj] using this))
              rw [if_neg hne]
            · rw [if_neg h1]
          rw [this, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Matrix.mulVec_mulVec, hK0_id]
    have hre_eq := congrArg Complex.re hpref_sum
    simp only [Complex.re_sum, Complex.ofReal_re] at hre_eq
    have hpref_r : ∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
          ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 =
        ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
          ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) ω‖ ^ 2 := by
      rw [show (∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
          ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2) =
          (∑ r₀ ∈ prefixSeqs P.L des ((s : ℕ) + 1),
            ∑ r ∈ (prefixSeqs P.L des t).filter (fun r => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
              ((∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2 : ℝ) : ℂ)).re by
            simp only [Complex.re_sum, Complex.ofReal_re]]
      rw [hpref_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      rw [LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re]
    rw [hpref_r]
    -- Apply pauli_orth_slot_mark (single L) and mark_le_ord_slot to each r₀
    have hpt : ∀ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
        ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) ω‖ ^ 2 ≤
          4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j)),
              ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
      intro r₀ hr₀
      have hr₀n : r₀ s = none := (Finset.mem_filter.mp hr₀).2
      have hsingle :
          ∑ ω, ‖(LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) ω‖ ^ 2 =
            ((4 : ℝ) ^ k)⁻¹ ^ 2 *
              (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s) ⬝ᵥ
                ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                    Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2) *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))).re := by
        have horth := pauli_orth_slot_mark P S des HP.a HP.p θ hs_A r₀
          (fun L' => if L' = L then recHistory P des VA VB ψ r₀ s else 0)
          (fun L' ω hω => by dsimp only; split_ifs; exact recHistory_blank P des VA VB ψ r₀ s ω hω; rfl)
        have hL_simp : ∀ x,
            (∑ L' : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L' s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                (if L' = L then recHistory P des VA VB ψ r₀ s else 0))) x =
            (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) x := by
          intro x
          rw [Finset.sum_eq_single L]
          · simp
          · intro L' _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ L)).elim
        have hR_simp :
            (∑ L' : LC.PIdx k,
              (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                  (if L' = L then recHistory P des VA VB ψ r₀ s else 0)) ⬝ᵥ
                ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                    Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2) *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                    (if L' = L then recHistory P des VA VB ψ r₀ s else 0)))).re) =
            (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s) ⬝ᵥ
              ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                  Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))).re := by
          rw [Finset.sum_eq_single L]
          · simp
          · intro L' _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ L)).elim
        calc _ = ∑ x, ‖(∑ L' : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L' s r₀) *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                      (if L' = L then recHistory P des VA VB ψ r₀ s else 0))) x‖ ^ 2 :=
                Finset.sum_congr rfl fun x _ => by rw [hL_simp x]
          _ = ((4 : ℝ) ^ k)⁻¹ ^ 2 * _ := horth
          _ = _ := by rw [hR_simp]
      have hm := mark_le_ord_slot P S des HP.a HP.p_pos.le (lt_of_le_of_lt HP.p_le_half (by norm_num))
        θ hs_A r₀ (fun ω hω => recHistory_blank P des VA VB ψ r₀ s ω hω)
      have hrat : 2 * HP.p / (1 - HP.p) ≤ 4 * HP.p := by
        have h1 : 1 / 2 ≤ 1 - HP.p := HP.half_le_one_sub_p
        rw [div_le_iff₀ (by linarith)]
        nlinarith [HP.p_pos]
      -- Connect RHS to recFinal fiber via sum_fiber_recHistory_eq
      let o_reg : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) := ordPairOp false 1
      let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s o_reg
      let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none)
      have hord_fiber :
          (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
              (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))))).re =
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
        let o_ref : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
          LAppMarkWAAux.envProdRefEnv fun i => if i = s then o_reg else 1
        have ho_lift : LC.liftRun P o_ref = o_run :=
          (LAppMarkWAAux.liftRun_envProdRefEnv_single P s o_reg).symm
        have ho_out : LC.lift P o_ref =
            envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s o_reg :=
          (LAppMarkWAAux.lift_envProdRefEnv_single P s o_reg).symm
        let J_ref := Ji ℛ_ref des P.pattern HP.a s r₀ .ref
        let Y_ref := o_refᴴ * (J_ref * J_ref) * o_ref
        have hY_supp : LC.SuppLT ((s : ℕ) + 1) Y_ref := by
          have ho_s : LC.SuppLT ((s : ℕ) + 1) o_ref :=
            LAppMarkWAAux.suppLT_envProdRefEnv_lt _ _ fun i hi => if_neg fun he => by subst he; omega
          have hJ_s : LC.SuppLT ((s : ℕ) + 1) J_ref := by
            rw [show J_ref = Ji ℛ_ref des P.pattern HP.a s r₀ .ref from rfl,
              Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r₀ (by simp)]
            refine (LC.SuppLT.sum _ fun H _ => ?_).smul _
            refine LC.SuppLT.mul ?_ ?_
            · intro r₁ r₂ κ₁ κ₂
              simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
                Matrix.one_apply]
              by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
              · rw [if_pos h]
                have heq : κ₁ = κ₂ ↔ LC.cutEnv ((s : ℕ) + 1) κ₁ = LC.cutEnv ((s : ℕ) + 1) κ₂ := by
                  constructor
                  · rintro rfl; rfl
                  · intro hc; funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
                    · simpa [LC.cutEnv_apply, hj] using congrFun hc j
                    · exact h j (not_lt.mp hj)
                simp only [heq]
              · rw [if_neg h, if_neg]
                · simp
                · intro hk; exact h fun j _ => congrFun hk j
            · intro r₁ r₂ κ₁ κ₂
              simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_slotIn,
                Matrix.kroneckerMap_apply, Matrix.one_apply, LAppMarkWAAux.slotInLens_op_apply]
              have hself₁ : LC.cutEnv ((s : ℕ) + 1) κ₁ s = κ₁ s := by simp [LC.cutEnv_apply]
              have hself₂ : LC.cutEnv ((s : ℕ) + 1) κ₂ s = κ₂ s := by simp [LC.cutEnv_apply]
              by_cases hr : r₁ = r₂
              · subst hr; simp only [if_true, one_mul]
                by_cases hge : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
                · rw [if_pos hge]
                  have hupd : (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) ↔
                      (∀ j : Fin P.L, j ≠ s →
                        LC.cutEnv ((s : ℕ) + 1) κ₁ j = LC.cutEnv ((s : ℕ) + 1) κ₂ j) := by
                    constructor
                    · intro h j hj; simp only [LC.cutEnv_apply]; split_ifs
                      · exact h j hj
                      · rfl
                    · intro h j hj; by_cases hlt : (j : ℕ) < (s : ℕ) + 1
                      · simpa [LC.cutEnv_apply, hlt] using h j hj
                      · exact hge j (not_lt.mp hlt)
                  rw [if_congr hupd rfl rfl, hself₁, hself₂]
                · rw [if_neg hge]
                  have hne : ¬ (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) := fun hall =>
                    hge fun j hj => hall j fun he => by subst he; omega
                  rw [if_neg hne]
              · simp [hr]
          exact (ho_s.conjTranspose.mul (hJ_s.mul hJ_s)).mul ho_s
        have hfib := LAppMarkWAAux.sum_fiber_recHistory_eq P des VA VB hA hB ψ s.isLt r₀ hY_supp
        rw [prefixSeqs_of_le P.L des le_rfl] at hfib
        have hLHS_f :
            (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))) ⬝ᵥ
              (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
                (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s))))).re =
            (star (recHistory P des VA VB ψ r₀ ((s : ℕ) + 1)) ⬝ᵥ
              (LC.liftRun P Y_ref *ᵥ recHistory P des VA VB ψ r₀ ((s : ℕ) + 1))).re := by
          have hhist : recHistory P des VA VB ψ r₀ ((s : ℕ) + 1) =
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) := by
            show LC.historyWith P _ ψ ((s : ℕ) + 1) = _
            rw [LC.historyWith_succ P _ ψ s.isLt]
            simp only [devSlot, sampleDevice, hr₀n, K0, Matrix.mulVec_mulVec]; rfl
          symm
          rw [hhist, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
          rw [show (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ *ᵥ
                (LC.liftRun P Y_ref *ᵥ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)))) =
              ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * LC.liftRun P Y_ref *
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s) *ᵥ
                (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ recHistory P des VA VB ψ r₀ s)) by
            simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]]
          rw [LC.conjTranspose_midOp_mul_liftRun_mul_midOp P s Y_ref]
          congr 1
          rw [← ho_lift, ← LAppMarkWAAux.liftRun_Ji_refEnv_eq]
          have hq : ∀ (A B : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))) v,
              star v ⬝ᵥ ((Aᴴ * (B * B) * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ ((B ^ 2) *ᵥ (A *ᵥ v)) :=
            fun A B v => by
              rw [sq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          dsimp only [Y_ref]
          rw [LC.liftRun_mul, LC.liftRun_mul, LC.liftRun_mul, ← LC.liftRun_conjTranspose]
          exact hq (LC.liftRun P o_ref) (LC.liftRun P J_ref) _
        have hRHS_f : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
            (star (recHistory P des VA VB ψ r P.L) ⬝ᵥ
              (LC.liftRun P Y_ref *ᵥ recHistory P des VA VB ψ r P.L)).re =
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
          intro r hr
          have hagree := (Finset.mem_filter.mp hr).2
          have hJ_eq : Ji ℛ_out des P.pattern HP.a s r .ref = LC.lift P J_ref := by
            dsimp only [J_ref]
            rw [show Ji ℛ_ref des P.pattern HP.a s r₀ .ref = Ji ℛ_ref des P.pattern HP.a s r .ref from
                (Ji_dependsBefore ℛ_ref des P.pattern HP.a s .ref r r₀
                  (fun j hj => hagree j (Nat.lt_succ_of_lt hj))).symm,
              Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r (by simp),
              Ji_eq_pauli_sum ℛ_out des P.pattern HP.a s r (by simp), LC.lift_smul]
            congr 1
            have hls : ∀ (u : Finset (LC.PIdx k))
                (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                LC.lift P (∑ H ∈ u, X H) = ∑ H ∈ u, LC.lift P (X H) := by
              intro u X; classical
              induction u using Finset.induction_on with
              | empty => simp [LC.lift]
              | insert H u hH ih => rw [Finset.sum_insert hH, Finset.sum_insert hH, LC.lift_add, ih]
            rw [hls]
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [LC.lift_mul]; congr 1
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _
          have ho_eq : ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r =
              LC.lift P o_ref *ᵥ recFinal P des VA VB ψ r := by
            rw [ordSideOp_mulVec_recFinal_eq P (LC.Ref k) des VA VB ψ r s, ho_out]
            -- on box A slot s, ordProj k and ordPairOp false 1 agree on recFinal
            have : ∀ ω, ((envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordProj k) -
                envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s o_reg) *ᵥ
                recFinal P des VA VB ψ r) ω = 0 := by
              intro ω
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun ω' _ => ?_
              have hsub_app : ∀ (M₁ M₂ : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) ω₁ ω₂,
                  (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s M₁ -
                    envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s M₂) ω₁ ω₂ =
                  envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (M₁ - M₂) ω₁ ω₂ := by
                intro M₁ M₂ ω₁ ω₂; simp only [Matrix.sub_apply, envRegOp_apply]
                split_ifs <;> simp
              rw [hsub_app, envRegOp_apply]
              split_ifs
              · cases hω's : ω'.2.2 s with
                | none =>
                  refine mul_eq_zero_of_left ?_ _
                  cases ω.2.2 s with
                  | none => simp [ordProj, o_reg, ordPairOp_apply, ordPart]
                  | some c => cases c with
                    | inr l => cases l <;> simp [ordProj, o_reg, ordPairOp_apply, ordPart, Matrix.diagonal_apply]
                    | inl l => cases l <;> simp [ordProj, o_reg, ordPairOp_apply, ordPart, Matrix.diagonal_apply]
                | some c => cases c with
                  | inr l =>
                    have hz : recFinal P des VA VB ψ r ω' = 0 := by
                      rw [show recFinal P des VA VB ψ r = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                        LC.final P VA VB ψ from devFinal_eq ..]
                      rw [Matrix.mulVec, dotProduct]
                      refine Finset.sum_eq_zero fun q _ => ?_
                      by_cases hK : regKraus des (r s) (ω'.2.2 s) (q.2.2 s) = 0
                      · simp only [devOut, Matrix.of_apply]
                        split_ifs
                        · rw [Finset.prod_eq_zero (Finset.mem_univ s) hK, zero_mul]
                        · simp
                      · cases hqs : q.2.2 s with
                        | none =>
                          have : regKraus des (r s) (some (Sum.inr l)) none = 0 := by
                            cases r s <;> simp [regKraus, ordPart]
                          exact absurd (by rwa [hω's, hqs]) hK
                        | some cq => cases cq with
                          | inl lq =>
                            have : regKraus des (r s) (some (Sum.inr l)) (some (Sum.inl lq)) = 0 := by
                              cases r s <;> cases lq <;> cases l <;>
                                simp [regKraus, ordPart]
                            exact absurd (by rwa [hω's, hqs]) hK
                          | inr lq =>
                            have hhist_inr : ∀ (τ : ℕ) (q' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
                                q'.2.2 s = some (Sum.inr lq) → LC.history P VA VB ψ τ q' = 0 := by
                              intro τ
                              induction τ with
                              | zero =>
                                intro q' hq'
                                exact LC.history_blank P VA VB ψ (j := s) (Nat.zero_le _) (by simp [hq'])
                              | succ τ ih =>
                                intro q' hq'
                                by_cases hτL : τ < P.L
                                · rw [LC.history_succ P VA VB ψ hτL, LC.midOp_mulVec_apply]
                                  refine Finset.sum_eq_zero fun y _ => ?_
                                  rw [LC.slotOp_mulVec_apply]
                                  by_cases hτs : τ = (s : ℕ)
                                  · have hj : (⟨τ, hτL⟩ : Fin P.L) = s := Fin.ext hτs
                                    rw [hj, hq']
                                    simp [TC.Protocol.slotKraus, hs_A, TC.Protocol.boxKraus]
                                  · have hne : s ≠ ⟨τ, hτL⟩ := fun h => hτs (congrArg Fin.val h).symm
                                    have hupd : Function.update q'.2.2 ⟨τ, hτL⟩ none s = some (Sum.inr lq) := by
                                      rw [Function.update_of_ne hne, hq']
                                    cases q'.2.2 ⟨τ, hτL⟩ with
                                    | none => simp
                                    | some l =>
                                      simp only [Option.elim_some]
                                      have hz : ∑ z, P.slotKraus (TC.krausOf VA) (TC.krausOf VB)
                                          ⟨τ, hτL⟩ l y.1 z *
                                          LC.history P VA VB ψ τ ((z, y.2), q'.2.1,
                                            Function.update q'.2.2 ⟨τ, hτL⟩ none) = 0 :=
                                        Finset.sum_eq_zero fun z _ => by rw [ih _ hupd, mul_zero]
                                      rw [hz, mul_zero]
                                · rw [LC.history_succ_of_le P VA VB ψ (not_lt.mp hτL)]
                                  exact ih q' hq'
                            have hfin0 : LC.final P VA VB ψ q = 0 := by
                              rw [LC.final_def, LC.postOp_mulVec_apply]
                              exact Finset.sum_eq_zero fun y _ => by rw [hhist_inr P.L _ hqs, mul_zero]
                            simp [hfin0]
                    rw [hz, mul_zero]
                  | inl l =>
                    cases ω.2.2 s with
                    | none =>
                      refine mul_eq_zero_of_left ?_ _
                      cases l <;> simp [ordProj, o_reg, ordPairOp_apply, ordPart, Matrix.diagonal_apply]
                    | some c₂ => cases c₂ with
                      | inr l₂ =>
                        refine mul_eq_zero_of_left ?_ _
                        cases l <;> cases l₂ <;> simp [ordProj, o_reg, ordPairOp_apply, ordPart,
                          Matrix.diagonal_apply]
                      | inl l₂ =>
                        refine mul_eq_zero_of_left ?_ _
                        cases l <;> cases l₂
                        all_goals
                          try (simp [ordProj, o_reg, ordPairOp_apply, ordPart, Matrix.diagonal_apply]; done)
                        rename_i f₁ u₁ v₁ f₂ u₂ v₂
                        simp only [ordProj, o_reg, ordPairOp_apply, ordPart, Matrix.sub_apply,
                          Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq, Option.some.injEq,
                          Sum.inl.injEq, LC.Lab2.ord.injEq, Option.isSome_some, if_true, and_self,
                          true_and]
                        by_cases hf : f₂ = f₁ <;> by_cases hu : u₂ = u₁ <;> by_cases hv : v₂ = v₁ <;>
                          simp [hf, hu, hv]
              · simp
            have hsub := funext this
            simp only [Matrix.sub_mulVec] at hsub
            exact funext fun x => sub_eq_zero.mp (congrFun hsub x)
          have hfin : recFinal P des VA VB ψ r =
              LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ recHistory P des VA VB ψ r P.L :=
            LC.finalWith_def P _ ψ
          have hJ_out_H : (Ji ℛ_out des P.pattern HP.a s r .ref)ᴴ =
              Ji ℛ_out des P.pattern HP.a s r .ref :=
            (sampleJ_isHermitian ℛ_out (by simp) (Cu_posDef des P.pattern HP.a s r).posSemidef.isHermitian).eq
          rw [← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self, ho_eq, hJ_eq, hfin,
            Matrix.mulVec_mulVec, ← LC.lift_mul, Matrix.mulVec_mulVec, ← LC.postOp_mul_liftRun,
            ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            LC.postOp_isometry, Matrix.one_mulVec]
          congr 1
          have hJ_ref_H : J_refᴴ = J_ref :=
            (sampleJ_isHermitian ℛ_ref (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian).eq
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            LC.liftRun_conjTranspose, ← LC.liftRun_mul]
          congr 2
          rw [Matrix.conjTranspose_mul, hJ_ref_H]
          simp only [Y_ref, Matrix.mul_assoc]
        rw [hLHS_f, ← congrArg Complex.re hfib, Complex.re_sum]
        exact Finset.sum_congr rfl hRHS_f
      rw [hsingle] at *
      have hnn : 0 ≤ (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
            recHistory P des VA VB ψ r₀ s))) ⬝ᵥ
          (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
            (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
              recHistory P des VA VB ψ r₀ s))))).re := by
        rw [show (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
              recHistory P des VA VB ψ r₀ s))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
              (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                recHistory P des VA VB ψ r₀ s))))).re =
            ∑ ω, ‖(Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ
              (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                recHistory P des VA VB ψ r₀ s)))) ω‖ ^ 2 by
          have hJH : (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ = Ji ℛ_run des P.pattern HP.a s r₀ .ref :=
            (sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian).eq
          have hsq_eq : ∀ (J : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)))
              (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
              Jᴴ = J → (star v ⬝ᵥ (J ^ 2 *ᵥ v)).re = ∑ ω, ‖(J *ᵥ v) ω‖ ^ 2 := fun J v hH => by
            rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              show star v ᵥ* J = star (J *ᵥ v) by rw [Matrix.star_mulVec, hH],
              LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re]
          exact hsq_eq _ _ hJH]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm' := hm.trans (mul_le_mul_of_nonneg_right hrat hnn)
      calc ((4 : ℝ) ^ k)⁻¹ ^ 2 * _
          ≤ ((4 : ℝ) ^ k)⁻¹ ^ 2 * (4 * HP.p * _) :=
            mul_le_mul_of_nonneg_left hm' (by positivity)
        _ = 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 * _ := by rw [hord_fiber]; ring
    calc _ ≤ ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
              4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
                ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                    ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
                  ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                    (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 :=
            Finset.sum_le_sum hpt
      _ = 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
            ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
              ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                  ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
                ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 :=
            (Finset.mul_sum ..).symm
      _ = 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
            refine congrArg (4 * HP.p / ((4 : ℝ) ^ k) ^ 2 * ·) ?_
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r₀, ⟨_, hr₀n⟩, hr⟩; rw [hr s (Nat.lt_succ_self _), hr₀n]
              · intro hrn
                refine ⟨fun j => if (j : ℕ) < (s : ℕ) + 1 then r j else none,
                  ⟨fun j hj => if_neg (not_lt.mpr hj), by simp [hrn]⟩,
                  fun j hj => (if_pos hj).symm⟩
            · intro r₁ hr₁ r₂ hr₂ hne
              change Disjoint _ _; rw [Finset.disjoint_left]; intro r h₁ h₂; apply hne
              have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
              have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
              have h₁' := (Finset.mem_filter.mp h₁).2
              have h₂' := (Finset.mem_filter.mp h₂).2
              funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
              · exact (h₁' j hj).symm.trans (h₂' j hj)
              · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
  -- Combine with counts_J
  have hcount := counts_J P (LC.outDataLens S) (LC.refDataLens k)
    (S.lens_lawful.snd.fst) (TC.Lens.Lawful.whole.fst.snd) des VA VB hA hB ψ hψ
    HP hL (hlam.trans (by norm_num)) (fun s => decide ((s : ℕ) < t ∧ P.pattern s = false))
    (Y := .ref) (fun _ _ => ⟨by simp, by simp⟩) (fun _ => 1)
    (fun _ => TC.norm_one_le) (fun _ _ _ _ => Commute.one_left _)
  have hnorm_rec : ∑ r, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 = 1 :=
    (devMass_sum P (sampleDevice P.L des) VA VB hA hB ψ).trans hψ
  rw [hexp]
  calc ∑ s ∈ T_A, ∑ r ∈ prefixSeqs P.L des t, ∑ ω,
          ‖(LC.liftRun P (markBW_r P des HP.a L s r) *ᵥ recHistory P des VA VB ψ r t) ω‖ ^ 2
      ≤ ∑ s ∈ T_A, 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 :=
        Finset.sum_le_sum hdiag
    _ = 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ r : SampleSeq P.L des,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L =>
                decide ((s : ℕ) < t ∧ P.pattern s = false) = true ∧ r s = none),
              ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ T_A) fun s _ hs => by
          have : ¬ ((s : ℕ) < t ∧ P.pattern s = false) := fun ⟨h1, h2⟩ =>
            hs (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩)
          simp [this]]
        refine Finset.sum_congr rfl fun s hs => ?_
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        have h2 := (Finset.mem_filter.mp hs).2
        by_cases hr : r s = none <;> simp [h1, h2, hr]
    _ ≤ 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ((2400 / cs.lam + 1212000) * HP.b * 1 + 25200 * Real.exp (-HP.b)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity [HP.p_pos])
        have hcount' : ∑ r : SampleSeq P.L des,
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L =>
                decide ((i : ℕ) < t ∧ P.pattern i = false) = true ∧ r i = none),
              ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a i r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 ≤
            (2400 / cs.lam + 1212000) * HP.b * 1 + 25200 * Real.exp (-HP.b) := by
          have h := hcount
          dsimp only at h
          simp_rw [Matrix.one_mulVec] at h
          rw [hnorm_rec] at h
          exact h
        exact hcount'
    _ ≤ (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
        have hexp : Real.exp (-HP.b) ≤ HP.b := by
          have : Real.exp (-HP.b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [HP.b_pos])
          linarith [HP.one_le_b]
        have hlam0 : 0 < cs.lam := cs.lam_pos
        have hconst : 4 * (2400 / cs.lam + 1212000 + 25200) ≤ 17000 / cs.lam := by
          have h1 : 4948800 ≤ 7400 / cs.lam := by
            rw [le_div_iff₀ hlam0]; linarith
          calc 4 * (2400 / cs.lam + 1212000 + 25200)
              = 9600 / cs.lam + 4948800 := by ring
            _ ≤ 9600 / cs.lam + 7400 / cs.lam := add_le_add le_rfl h1
            _ = 17000 / cs.lam := by ring
        have hinner : (2400 / cs.lam + 1212000) * HP.b * 1 + 25200 * Real.exp (-HP.b) ≤
            (2400 / cs.lam + 1212000 + 25200) * HP.b := by linarith
        calc 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
                ((2400 / cs.lam + 1212000) * HP.b * 1 + 25200 * Real.exp (-HP.b))
            ≤ 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 * ((2400 / cs.lam + 1212000 + 25200) * HP.b) :=
              mul_le_mul_of_nonneg_left hinner (div_nonneg (mul_nonneg (by norm_num) HP.p_pos.le) (sq_nonneg _))
          _ = 4 * (2400 / cs.lam + 1212000 + 25200) * (HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) := by ring
          _ ≤ (17000 / cs.lam) * (HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) :=
              mul_le_mul_of_nonneg_right hconst (div_nonneg (mul_nonneg HP.p_pos.le HP.b_pos.le) (sq_nonneg _))
          _ = (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by ring

private theorem liftRun_devPrefixRefEnv_mulVec_history
    (des : Design (TC.Dat k))
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    (t : ℕ) (r : SampleSeq P.L des) :
    LC.liftRun P (devPrefixRefEnv P.L des t r) *ᵥ LC.history P VA VB ψ t =
      recHistory P des VA VB ψ r t := by
  have aux : ∀ τ : ℕ, τ ≤ t →
      LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun j =>
          if (j : ℕ) < τ then regKraus des (r j) else 1) *ᵥ LC.history P VA VB ψ τ =
        recHistory P des VA VB ψ r τ := by
    intro τ
    induction τ with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, if_false, LAppMarkWAAux.envProdRefEnv_one, LC.liftRun_one,
        Matrix.one_mulVec]
      rfl
    | succ τ ih =>
      intro hτ
      by_cases hτL : τ < P.L
      · let j : Fin P.L := ⟨τ, hτL⟩
        have hfact : LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L =>
              if (i : ℕ) < τ + 1 then regKraus des (r i) else 1) =
            LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L => if i = j then regKraus des (r j) else 1) *
            LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L =>
              if (i : ℕ) < τ then regKraus des (r i) else 1) := by
          rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext i
          by_cases hi : (i : ℕ) < τ
          · have hne : i ≠ j := fun h => by subst h; dsimp only [j] at hi; omega
            simp [hi, Nat.lt_succ_of_lt hi, hne]
          · by_cases he : i = j
            · subst he; simp [j]
            · have : ¬ (i : ℕ) < τ + 1 := by
                intro h; apply he; exact Fin.ext (by dsimp only [j]; omega)
              simp [hi, he, this]
        have hreg : LC.liftRun P
            (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L => if i = j then regKraus des (r j) else 1) =
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) :=
          (LAppMarkWAAux.liftRun_envProdRefEnv_single P j (regKraus des (r j))).symm
        have hsupp : LC.SuppLT τ (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
            if (i : ℕ) < τ then regKraus des (r i) else 1) :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt τ _ fun i hi => if_neg (not_lt.mpr hi)
        rw [LC.history_succ P VA VB ψ hτL,
          show recHistory P des VA VB ψ r (τ + 1) =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r τ)) by
            show LC.historyWith P _ ψ (τ + 1) = _
            rw [LC.historyWith_succ P _ ψ hτL]
            simp only [devSlot, sampleDevice, j, Matrix.mulVec_mulVec]; rfl]
        rw [hfact, LC.liftRun_mul, hreg]
        have hcm : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) :=
          envRegOp_commute_midOp P (LC.Ref k) j j _
        have hmat :
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                if (i : ℕ) < τ then regKraus des (r i) else 1) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              LC.slotOp P (LC.Ref k) VA VB j =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.slotOp P (LC.Ref k) VA VB j *
              LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                if (i : ℕ) < τ then regKraus des (r i) else 1) := by
          calc _ = envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  (LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                    if (i : ℕ) < τ then regKraus des (r i) else 1) *
                    LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) *
                  LC.slotOp P (LC.Ref k) VA VB j := by simp only [Matrix.mul_assoc]
            _ = envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
                    LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                      if (i : ℕ) < τ then regKraus des (r i) else 1)) *
                  LC.slotOp P (LC.Ref k) VA VB j := by rw [← LC.midOp_mul_liftRun P j]
            _ = (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) *
                  (LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                    if (i : ℕ) < τ then regKraus des (r i) else 1) *
                    LC.slotOp P (LC.Ref k) VA VB j) := by simp only [Matrix.mul_assoc]
            _ = (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
                  envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j))) *
                  (LC.slotOp P (LC.Ref k) VA VB j *
                    LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                      if (i : ℕ) < τ then regKraus des (r i) else 1)) := by
                  rw [hcm, LC.liftRun_mul_slotOp P VA VB hsupp le_rfl]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [← ih (by omega)]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        rw [hmat]
      · have hge : P.L ≤ τ := not_lt.mp hτL
        have hf : (fun i : Fin P.L => if (i : ℕ) < τ + 1 then regKraus des (r i) else 1) =
            (fun i : Fin P.L => if (i : ℕ) < τ then regKraus des (r i) else 1) := funext fun i => by
          rw [if_pos (lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hge)),
            if_pos (lt_of_lt_of_le i.isLt hge)]
        rw [hf, LC.history_succ_of_le P VA VB ψ hge,
          show recHistory P des VA VB ψ r (τ + 1) = recHistory P des VA VB ψ r τ from
            LC.historyWith_succ_of_le P _ ψ hge]
        exact ih (by omega)
  exact aux t le_rfl

set_option maxHeartbeats 2400000 in
/-- **Pointwise compressed prefix bound on `B_L`**:
`‖B_{L, <t} v_first(t)‖² ≤ (17000 / cs.lam) * p * b / N²`. -/
theorem BL_prefix_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) (t : ℕ) (L : LC.PIdx k) :
    ∑ ω, ‖(LC.liftRun P (BL_prefix P des HP.a t L) *ᵥ
        LC.history P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.basisInput S false) t) ω‖ ^ 2 ≤
      (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hlift_sum : ∀ (u : Finset (SampleSeq P.L des))
      (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.liftRun P (∑ r ∈ u, X r) = ∑ r ∈ u, LC.liftRun P (X r) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.liftRun]
    | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.liftRun_add, ih]
  have hrec := liftRun_devPrefixRefEnv_mulVec_history P des VA VB ψ t
  rw [BL_prefix_eq_sum_prefix, hlift_sum, Matrix.sum_mulVec]
  have hrew : ∀ r ∈ prefixSeqs P.L des t,
      LC.liftRun P ((devPrefixRefEnv P.L des t r)ᴴ * BL_prefix_r P des HP.a t L r *
          devPrefixRefEnv P.L des t r) *ᵥ LC.history P VA VB ψ t =
        LC.liftRun P (devPrefixRefEnv P.L des t r)ᴴ *ᵥ
          (LC.liftRun P (BL_prefix_r P des HP.a t L r) *ᵥ recHistory P des VA VB ψ r t) := by
    intro r _
    rw [LC.liftRun_mul, LC.liftRun_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrec r]
  rw [Finset.sum_congr rfl hrew]
  exact (devPrefix_conjTranspose_sum_mulVec_normSq_le P des t
      (fun r => LC.liftRun P (BL_prefix_r P des HP.a t L r) *ᵥ recHistory P des VA VB ψ r t)).trans
    (sum_BL_prefix_r_sq_le P S des HP hL hlam θ t L)

/-- **Pointwise final bound on `B_L`**: `‖B_L v_first(θ)‖² ≤ (17000 / cs.lam) * p * b / N²`. -/
theorem BL_final_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) (L : LC.PIdx k) :
    ∑ ω, ‖(LC.lift P (BL P des HP.a L) *ᵥ
        LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) ω‖ ^ 2 ≤
      (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
  rw [← BL_prefix_of_le P des HP.a le_rfl L, LC.final_def, Matrix.mulVec_mulVec,
    ← LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec,
    LAppMarkWAAux.sum_normSq_mulVec_of_isometry _ (LC.postOp_isometry P)]
  exact BL_prefix_sq_le P S des HP hL hlam θ P.L L

/-- **`BL_prefix_le`** (plan name; `[H19]` (1)–(3)): on every prefix `t : ℕ`,
`‖B_{L, <t} v_first(t)‖₂² ≤ (17000 / cs.lam) * p * b / N²`. -/
theorem BL_prefix_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (t : ℕ) (L : LC.PIdx k) :
    LC.L2 (LC.haar2 k) (fun θ =>
        LC.liftRun P (BL_prefix P des HP.a t L) *ᵥ
          LC.history P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.basisInput S false) t) ^ 2 ≤
      (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
  have hRHS : 0 ≤ (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
    positivity [cs.lam_pos, HP.p_pos, HP.b_pos]
  have h := LC.L2_le_of_forall_le (LC.haar2 k) (Real.sqrt_nonneg _) fun θ => by
    rw [Real.sq_sqrt hRHS]
    exact BL_prefix_sq_le P S des HP hL hlam θ t L
  calc _ ≤ (Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (LC.L2_nonneg _ _) h 2
    _ = _ := Real.sq_sqrt hRHS

/-- Final-output `L²` bound on `B_L`: `‖B_L v_first‖₂² ≤ (17000 / cs.lam) * p * b / N²`. -/
theorem BL_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (L : LC.PIdx k) :
    LC.L2 (LC.haar2 k) (fun θ =>
        LC.lift P (BL P des HP.a L) *ᵥ
          LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) ^ 2 ≤
      (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
  have hRHS : 0 ≤ (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 := by
    positivity [cs.lam_pos, HP.p_pos, HP.b_pos]
  have h := LC.L2_le_of_forall_le (LC.haar2 k) (Real.sqrt_nonneg _) fun θ => by
    rw [Real.sq_sqrt hRHS]
    exact BL_final_sq_le P S des HP hL hlam θ L
  calc _ ≤ (Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (LC.L2_nonneg _ _) h 2
    _ = _ := Real.sq_sqrt hRHS

/-- Pauli decomposition of the weighted mark output test `M_W`:
`M_W = Π^C_0 Π_⊥ ∑_L L_F B_L`. -/
theorem weightedMarkTest_eq_sum_BL (a : ℝ) :
    weightedMarkTest P S des a =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S) *
        ∑ L : LC.PIdx k, (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (BL P des a L) := by
  have hlift_sum_s : ∀ (u : Finset (Fin P.L))
      (X : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ i ∈ u, X i) = ∑ i ∈ u, LC.lift P (X i) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]
  have hlift_sum_H : ∀ (u : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ i ∈ u, X i) = ∑ i ∈ u, LC.lift P (X i) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]
  have hcomm_out : ∀ (A : CMatrix (TC.Dat k))
      (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute ((LC.outRegs P S).op1 .out A) (LC.lift P X) := by
    intro A X
    rw [LC.outRegs, TC.Regs.cfg_op1_out, LC.lift]
    show ((LC.outDataLens S).op A ⊗ₖ 1) * (1 ⊗ₖ X) = (1 ⊗ₖ X) * ((LC.outDataLens S).op A ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hcomm_out_dev : ∀ (A : CMatrix (TC.Dat k)) (r : SampleSeq P.L des),
      Commute ((LC.outRegs P S).op1 .out A) (devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
    intro A r
    rw [← lift_devOutRefEnv_eq]; exact hcomm_out A _
  have hcomm_out_J : ∀ (A : CMatrix (TC.Dat k)) (s : Fin P.L) (r : SampleSeq P.L des),
      Commute ((LC.outRegs P S).op1 .out A) (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
    intro A s r
    rw [Ji_eq_pauli_sum (LC.outRegs P S) des P.pattern a s r (by simp)]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    exact ((LC.outRegs P S).op1_commute (by simp) _ _).mul_right
      ((LC.outRegs P S).op1_commute (by simp) _ _)
  unfold weightedMarkTest weightedMarkSum BL
  congr 1
  have hlift_sum_s_eq :
      ∑ L : LC.PIdx k, (LC.outRegs P S).op1 .out (LC.pauli L) *
          LC.lift P (∑ s : Fin P.L, markBW P des a L s) =
        ∑ s : Fin P.L, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) := by
    simp_rw [hlift_sum_s, Finset.mul_sum]; exact Finset.sum_comm
  rw [hlift_sum_s_eq]
  have hdrop :
      ∑ s : Fin P.L, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) =
        ∑ s ∈ markSlotsA P, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
      have ht : P.pattern s = true := by
        cases h : P.pattern s
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩) hs
        · rfl
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [markBW_of_pattern_true P des a L ht, show LC.lift P 0 = 0 by simp [LC.lift], mul_zero]
  rw [hdrop]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  simp_rw [lift_markBW_eq, if_pos hsA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
          (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
            Ji (LC.outRegs P S) des P.pattern a s r .ref *
            (LC.outRegs P S).bellAt .out (.slotOut s)) *
          devOut P (LC.Ref k) (sampleDevice P.L des) r
      = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
          (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
            Ji (LC.outRegs P S) des P.pattern a s r .ref *
            ((4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
              (LC.outRegs P S).op1 .out (LC.pauli L) *
                (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ)) *
          devOut P (LC.Ref k) (sampleDevice P.L des) r := by
          rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    _ = ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) *
            ((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              LC.lift P (markBW_r P des a L s r) *
              devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
          rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
            Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          congr 1
          have hdevH : Commute ((LC.outRegs P S).op1 .out (LC.pauli L))
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
            rw [← lift_devOutRefEnv_eq, LC.lift_conjTranspose]; exact hcomm_out _ _
          have hJ_out := hcomm_out_J (LC.pauli L) s r
          have hsign_out := hcomm_out (LC.pauli L) (LC.markSignAt (LC.Ref k) P.L k s)
          have hJ_lift : Ji (LC.outRegs P S) des P.pattern a s r .ref =
              LC.lift P (Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref) := by
            rw [Ji_eq_pauli_sum (LC.outRegs P S) des P.pattern a s r (by simp),
              Ji_eq_pauli_sum (markW_refEnvRegs P.L k) des P.pattern a s r (by simp), LC.lift_smul]
            congr 1
            rw [hlift_sum_H]
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [LC.lift_mul]; congr 1
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
          have hL_lift : (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ =
              LC.lift P ((markW_refEnvRegs P.L k).op1 (.slotOut s) (LC.pauli L)ᵀ) :=
            TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
          rw [markBW_r, if_pos hsA, LC.lift_smul, LC.lift_mul, LC.lift_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul]
          congr 1
          calc (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                    Ji (LC.outRegs P S) des P.pattern a s r .ref *
                    ((LC.outRegs P S).op1 .out (LC.pauli L) *
                      (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ)) *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r
              = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                  (Ji (LC.outRegs P S) des P.pattern a s r .ref *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  Ji (LC.outRegs P S) des P.pattern a s r .ref *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                    rw [← hJ_out.eq]; simp only [Matrix.mul_assoc]
            _ = ((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                  Ji (LC.outRegs P S) des P.pattern a s r .ref *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                    rw [← hsign_out.eq]; simp only [Matrix.mul_assoc]
            _ = _ := by
                    rw [← hdevH.eq, hJ_lift, hL_lift]; simp only [Matrix.mul_assoc]

/-- **Pointwise `outputW_le` for any output-side unitary correction `U`** (covers both
`LC.markCorr S θ` and `LC.wtCorr S false θ` of `LCWeights`):
`‖M_W (Uᴴ ⊗ 1_Ref) v_first(θ)‖ ≤ (131 / √cs.lam) √(p b)`. -/
theorem outputW_pt_le_of_unitary {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k)
    (U : CMatrix (Fin 2 × Fin D)) (hU : Uᴴ * U = 1) :
    Real.sqrt (∑ ω,
        ‖(weightedMarkTest P S des HP.a *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ω‖ ^ 2) ≤
      (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have hRHS_eq :
      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ =
        (Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
    ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
    simp only [LC.outRefOp, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j₁ = j₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hκ : κ₁ = κ₂ <;>
      simp [hj, hr, hκ, eq_comm]
  have hcomm_U : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (LC.lift P X)
        ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ) := by
    intro X
    show LC.lift P X * _ = _ * LC.lift P X
    rw [hRHS_eq]
    change ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ X) *
        ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) =
      ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ X)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hnorm_U : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ v) ω‖ ^ 2 ≤
        ∑ ω, ‖v ω‖ ^ 2 := by
    intro v
    have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    have hiso : ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))ᴴ *
        ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUU, Matrix.mul_one, Matrix.mul_one]
      simp
    rw [hRHS_eq]
    exact le_of_eq (LAppMarkWAAux.sum_normSq_mulVec_of_isometry _ hiso v)
  have hnorm_ctrl : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S) *ᵥ v) ω‖ ^ 2 ≤
        ∑ ω, ‖v ω‖ ^ 2 := by
    intro v
    have hdiag : ∀ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S) *ᵥ v) ω =
          if ω.1.1.1 = 0 ∧ S.path ω.1.1.2 = some .bot then v ω else 0 := by
      intro ⟨⟨⟨c, d⟩, j⟩, r, κ⟩
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ ω' : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrlBotOut S) (((c, d), j), r, κ) ω' =
            if ω' = (((c, d), j), r, κ) then
              (if c = 0 ∧ S.path d = some .bot then 1 else 0)
            else 0 := by
        intro ⟨⟨⟨c', d'⟩, j'⟩, r', κ'⟩
        simp only [LC.outRefOp, ctrlBotOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.single_apply, S.pathProj_apply, Prod.mk.injEq]
        by_cases he : c = c' ∧ d = d' ∧ j = j' ∧ r = r' ∧ κ = κ'
        · rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [and_self, if_true]
          by_cases h1 : c = 0 <;> by_cases h2 : S.path d = some .bot <;> simp [h1, h2, Ne.symm]
        · rw [if_neg (by tauto)]
          by_cases hc : c = c'
          · by_cases hd : d = d'
            · by_cases hj : j = j'
              · by_cases hr : r = r'
                · have hκ : κ ≠ κ' := fun h => he ⟨hc, hd, hj, hr, h⟩; simp [hc, hd, hj, hr, hκ]
                · simp [hc, hd, hj, hr]
              · simp [hc, hd, hj]
            · simp [hc, hd]
          · simp only [Matrix.of_apply]
            by_cases h0 : 0 = c ∧ 0 = c'
            · exact absurd (h0.1.symm.trans h0.2) hc
            · simp [h0]
      simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> simp
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hdiag ω]; split_ifs
    · exact le_rfl
    · simp
  have hnorm_pauli : ∀ (L : LC.PIdx k) (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      ∑ ω, ‖((LC.outRegs P S).op1 .out (LC.pauli L) *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := by
    intro L v
    have hH := (LC.outRegs P S).op1_isHermitian .out (LC.pauli_isHermitian L)
    have hsq : ((LC.outRegs P S).op1 .out (LC.pauli L))ᴴ * (LC.outRegs P S).op1 .out (LC.pauli L) =
        (LC.outRegs P S).op1 .out 1 := by
      rw [hH.eq, ← (LC.outRegs P S).op1_mul, LC.pauli_mul_self]
    have hle : ((LC.outRegs P S).op1 .out 1) ≤ 1 := by
      rw [Matrix.le_iff]
      have hP := (LC.outRegs P S).op1_isHermitian .out Matrix.isHermitian_one
      have hP2 : (LC.outRegs P S).op1 .out 1 * (LC.outRegs P S).op1 .out 1 =
          (LC.outRegs P S).op1 .out 1 := by rw [← (LC.outRegs P S).op1_mul, Matrix.mul_one]
      have hsub : (1 - (LC.outRegs P S).op1 .out 1)ᴴ * (1 - (LC.outRegs P S).op1 .out 1) =
          1 - (LC.outRegs P S).op1 .out 1 := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero]
      rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
    have heq : (∑ ω, ‖((LC.outRegs P S).op1 .out (LC.pauli L) *ᵥ v) ω‖ ^ 2) =
        (star v ⬝ᵥ ((LC.outRegs P S).op1 .out 1 *ᵥ v)).re := by
      rw [← hsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re]
    rw [heq]; simpa using hq
  have htri : ∀ (u : Finset (LC.PIdx k))
      (f : LC.PIdx k → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      Real.sqrt (∑ ω, ‖(∑ i ∈ u, f i) ω‖ ^ 2) ≤ ∑ i ∈ u, Real.sqrt (∑ ω, ‖f i ω‖ ^ 2) := by
    intro u f
    let g : LC.PIdx k → EuclideanSpace ℂ (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      fun i => WithLp.toLp 2 (f i)
    have h := norm_sum_le u g
    have hsum : (∑ i ∈ u, g i).ofLp = ∑ i ∈ u, f i := by
      ext ω; simp [g, WithLp.ofLp_sum]
    simpa only [EuclideanSpace.norm_eq, hsum, g] using h
  rw [weightedMarkTest_eq_sum_BL P S des HP.a, ← Matrix.mulVec_mulVec]
  refine (Real.sqrt_le_sqrt (hnorm_ctrl _)).trans ?_
  rw [Matrix.sum_mulVec]
  refine (htri Finset.univ _).trans ?_
  have hterm : ∀ L : LC.PIdx k,
      Real.sqrt (∑ ω, ‖(((LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (BL P des HP.a L)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ω‖ ^ 2) ≤
        Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) := by
    intro L
    refine Real.sqrt_le_sqrt ?_
    rw [← Matrix.mulVec_mulVec]
    refine (hnorm_pauli L _).trans ?_
    rw [Matrix.mulVec_mulVec, (hcomm_U _).eq, ← Matrix.mulVec_mulVec]
    exact (hnorm_U _).trans (BL_final_sq_le P S des HP hL hlam θ L)
  calc ∑ L : LC.PIdx k, _
      ≤ ∑ _L : LC.PIdx k, Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) :=
        Finset.sum_le_sum fun L _ => hterm L
    _ = (4 : ℝ) ^ k * Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (LC.PIdx k) = 4 ^ k by
            simp [← mul_pow],
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = Real.sqrt ((17000 / cs.lam) * HP.p * HP.b) := by
        rw [Real.sqrt_div (by positivity [cs.lam_pos, HP.p_pos, HP.b_pos]),
          Real.sqrt_sq (by positivity)]
        field_simp
    _ = Real.sqrt (17000 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
        rw [show (17000 / cs.lam) * HP.p * HP.b = (17000 / cs.lam) * (HP.p * HP.b) by ring,
          Real.sqrt_mul (by positivity [cs.lam_pos])]
    _ ≤ (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_div (by norm_num)]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]; constructor <;> norm_num

/-- **`L²` `outputW_le` for any output-side unitary family `U θ`** (consumer bridge for
`LAppLemma10` with `W.wFirst θ`). -/
theorem outputW_le_L2_of_unitary {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768)
    (U : LC.Theta2 k → CMatrix (Fin 2 × Fin D)) (hU : ∀ θ, (U θ)ᴴ * U θ = 1) :
    LC.L2 (LC.haar2 k) (fun θ =>
        weightedMarkTest P S des HP.a *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ≤
      (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have hRHS : 0 ≤ (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
    positivity [cs.lam_pos]
  exact LC.L2_le_of_forall_le (LC.haar2 k) hRHS fun θ => by
    have h := outputW_pt_le_of_unitary P S des HP hL hlam θ (U θ) (hU θ)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

/-- **`outputW_le`** (plan name; `[H19]` (4)):
`‖M_W w_first‖₂ ≤ (131 / √cs.lam) √(p b)`. -/
theorem outputW_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) :
    LC.L2 (LC.haar2 k) (fun θ =>
        weightedMarkTest P S des HP.a *ᵥ LC.markW P S HP.p 0 0 0 θ) ≤
      (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
  let U : LC.Theta2 k → CMatrix (Fin 2 × Fin D) := fun θ =>
    (Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (LC.markRot S θ + (1 - S.pathProj TC.Path.bot)) +
      (Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))
  have hU : ∀ θ, (U θ)ᴴ * U θ = 1 := fun θ => by
    have hm := LC.markCorr_mem_unitaryGroup S θ
    have heq : LC.markCorr S θ = U θ ⊗ₖ (1 : CMatrix (LC.Ref k)) := rfl
    rw [heq] at hm
    have h1 : ((U θ)ᴴ * U θ) ⊗ₖ (1 : CMatrix (LC.Ref k)) = 1 := by
      have hm' := Matrix.mem_unitaryGroup_iff'.mp hm
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hm'
      exact hm'
    ext i j
    have h0 := congrFun (congrFun h1 (i, (0, 0, 0))) (j, (0, 0, 0))
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h0
  exact outputW_le_L2_of_unitary P S des HP hL hlam U hU

/-- Coarse `1 / cs.lam` form of `outputW_le` (for combining with `derivW_le` under `λ ≤ 1/768`). -/
theorem outputW_le_div_lam_of_unitary {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768)
    (U : LC.Theta2 k → CMatrix (Fin 2 × Fin D)) (hU : ∀ θ, (U θ)ᴴ * U θ = 1) :
    LC.L2 (LC.haar2 k) (fun θ =>
        weightedMarkTest P S des HP.a *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ≤
      (5 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  refine (outputW_le_L2_of_unitary P S des HP hL hlam U hU).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hs0 : 0 < Real.sqrt cs.lam := Real.sqrt_pos.2 hlam0
  rw [div_le_div_iff₀ hs0 hlam0]
  have hsq : (131 * Real.sqrt cs.lam) ^ 2 ≤ (5 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam0.le]
    linarith
  have h1 : 131 * Real.sqrt cs.lam ≤ 5 := by nlinarith [hsq, hs0]
  calc 131 * cs.lam = (131 * Real.sqrt cs.lam) * Real.sqrt cs.lam := by
        rw [mul_assoc, Real.mul_self_sqrt hlam0.le]
    _ ≤ 5 * Real.sqrt cs.lam := mul_le_mul_of_nonneg_right h1 hs0.le

end PrefixAndOutput

end

end Indefinite.LApp
