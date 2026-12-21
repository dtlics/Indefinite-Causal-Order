import Indefinite.LAppWeightsDefA
import Indefinite.LAppOrderedMass

/-!
# Low-range weights of Appendix D: `Q_s`, `B_t`, `R_s`, `E_{st}` (`LAppWeightsDef`)

Tier C module `LAppWeightsDef` (row `LAppWeightsDef` of Tier C outline Part 5.7, Lemma 9
chain).  The generic register-level layer `LAppWeightsDefA` (`TagProjData`, `tagBlockProj`,
`weightL`, `weightK`, `weightB`, `retSumAt`, `bellResolventAt`, `weightRAt`, `weightPAt`,
`weightEAt` and all abstract bounds/commutations/transfers) is imported and re-exported;
consumers (`LAppFirstTerm`, `LAppDyadic`, `LAppRetained`, `LAppMeanLow`, `LAppNormLow`,
`LAppFixedWeights`) import this file only.

**Paper.**  Appendix D (`sections/weights.tex`), opening (`eq:weightsB`, `eq:weightsE`),
subsections `app:symbols`, `app:lost`, `app:derivlow`, Appendix F (`sections/unequal.tex`,
lines 80–85: `θ = λ / y`), and Appendix C (`sections/locations.tex`, `app:fixed`, lines 292–298):
* `Q_s = Π^C_s Φ_{F O_s}`, `P_{st} = Π^C_s Π^P_t Φ_{I_s O_t}`, `L_t = Π^P_t Φ_{R I_t}`;
* `K_t = (1 + θ ∑_{j < t} L_j)⁻¹`, `B_t = D_Rᴴ K_t L_t K_t D_R`;
* `R_s = [(1 + λ ∑_{i < s} Π^C_i Φ_{Y I_i})⁻¹]^{T_Y}_{Y → I_s}`, `E_{st} = E_{O_t}ᴴ R_s P_{st} R_s E_{O_t}`;
* `∑_t B_t ⪯ ((1 + θ) / θ) I` (`⪯ (2 / λ) y I` for `θ = λ / y`), `0 ⪯ B_t ⪯ I`,
  `∑_t B_t² ⪯ ((1 + θ) / θ) I`;
* `0 ⪯ R_s ⪯ (1 + λ) I`, `∑_{s < t} E_{st} ⪯ ((1 + λ) / λ) I` (`⪯ (2 / λ) I` for `λ ≤ 1`);
* `av_{O_t} E_{st} = N⁻¹ Π^C_s Π^P_t R_s ((E Eᴴ)ᵀ)_{I_s} R_s ⪯ N⁻¹ Π^C_s Π^P_t R_s² ⪯ ((1 + λ)² / N) I`.

**Plan.**  Tier C outline Part 5.7 (row `LAppWeightsDef`: imports `LAppOrderedMass`,
`LAppTransfer`, `LAppLoewner`), Part 3.2 (split rule), R5, R6; lower-bound appendix outline Def B.4,
`[L18]`–`[L25]`, `[X3]`, and §5.3 entry `LAppWeightsDef` (`Kt`, `Bt`, `Rs`, `Est`, `sum_Bt_le`,
`Bt_le_one`, `sum_Est_le`, `avOut_Est`).

## Contents

* **Two-list weight parameters:** `outLen LP π` (`y = c` if `π = true`, `β` if `π = false`) and
  `outTheta LP π = cs.lam / outLen LP π`, with `one_add_outTheta_div_le`, `one_add_lam_div_le`,
  `one_add_lam_sq_le`.
* **`TagProjData` layouts:** `psiTagProjData` (on `PsiCfg`), `refEnvTagProjData` (on
  `LC.Ref k × LowEnv`), `midRegs`/`midTagProjData` (on `MidCfg`, placing `I_s` at `.out`), and
  `refEnvYRegs`/`refEnvYTagProjData` (on `TC.Cfg (TC.Dat k) (LC.Ref k) P.L _`, placing the
  auxiliary `Y` of `[L23]` at `.out`).
* **Def B.4 weights on `PsiCfg`** (for `LAppRetained` and `LAppFixedWeights`): `Qs`, `Lt`, `Kt`,
  `Bt`, `Rs`, `Pst`, `Est`, with **`sum_Bt_le`**, `sum_Bt_le_low`, **`Bt_le_one`**, `sum_Bt_sq_le`,
  `sum_Kt_Lt_Kt_le`, `Lt_mul_one_sub_Kt_sq_mul_Lt_le`, `Rs_bounds`, **`sum_Est_le`**,
  `sum_Est_le_low`, **`avOut_Est`**, `avOut_Est_le_sq`, `avOut_Est_le`, `sum_avOut_Est_le`, and
  pairwise commutations.
* **`RefEnv` weights and support (`LC.SuppLE`)** (for `LAppMeanLow`, `LAppNormLow`,
  `LAppDerivLow`): `LtEnv`, `KtEnv`, `BtEnv`, `RsEnv`, `PstEnv`, `EstEnv`, Kronecker-lifting
  identities `*_eq_one_kron`, bounds/commutations, and inline `LC.SuppLE` theorems.
* **Auxiliary-`Y` operator `DsAux`** (for `LAppNormLow` `[L23]`): `DsAux_eq_Rs_bell_Rs`,
  `DsAux_posSemidef`, `DsAux_le`, `sum_DsAux_le`, `avY_DsAux`, `avY_DsAux_le`,
  `DsAux_commute_op1_slotOut`.
* **`MidCfg` weights and `braFO` intertwining** (for `LAppFirstTerm`, `LAppDyadic`,
  `LAppRetained`): `LtMid`, `KtMid`, `RsMid`, diagonal descriptions of `tagBlockProj`, and
  `braFO_mul_tagCProj_of_ne`, `braFO_mul_tagPProj_of_ne`, `braFO_mul_op1_of_ne`,
  `braFO_mul_op1_slotIn_self`, `braFO_mul_Kt`, `braFO_mul_Bt`, `braFO_mul_Rs`.

## Conventions

* All weights are parameterized by `(κ : Type)` and arbitrary real strengths `θ, lam`, so both
  Lemma 9 (`κ = TC.Dat k`, `θ = outTheta LP π`, `lam = cs.lam`) and the fixed-error track
  `LAppFixedWeights` (`κ = Fin (fp.hiddenRows k)`, `θ = 1`) instantiate them directly.
* The returning box is `!π` (`retSlots = slotSet P (!π)`) and the outward box is `π`
  (`outSlots = slotSet P π`), matching `LAppOrderedMass`.
* `SuppLE` is written out inline (matching `LC.SuppLE` definitionally, as in
  `LAppTestsLow.fresh_expect_eq_avAt`), because this module does not import `LCHistory`.

## Proof routes

* `psiTagProjData`, `refEnvTagProjData`, `midTagProjData`, `refEnvYTagProjData`: direct from
  `LAppTestsLow` (and `Matrix.diagonal_mul`, `Matrix.mul_diagonal`, `TC.Lens.op_apply` on
  `MidCfg`, plus `one_kronecker_*` on `RefEnvYCfg`).
* Def B.4 theorems on `PsiCfg` and `RefEnv`: one-line specializations of `LAppWeightsDefA`, plus
  `commute_op2_of_commute_op1`, `weightRAt_commute_op1`, `weightB_commute_op1`,
  `weightB_commute_tag` for the `Qs` commutations (splitting `s = t`, where `tagC s * tagP s = 0`
  makes `Est s s = 0` and its `avAt` zero, from `s ≠ t`, where `Oreg s ≠ Oreg t`).
* `*_eq_one_kron`: `TC.Regs.cfg_op1_of_ne_out`, `TC.Regs.cfg_op2_of_ne_out`, `tagPProj_eq_one_kron`,
  `tagCProj_eq_one_kron`, `(1 ⊗ₖ A)⁻¹ = 1 ⊗ₖ A⁻¹`, and `ptAt_apply` / `avAt_apply`.
* `*_suppLE`: build inductively from the support of `op1 a A` (`a = .ref` or `slotIn j`/`slotOut j`
  with `j ≤ t`), closure under sums, products, scalars, `ptAt`/`avAt`, and inverses of positive
  definite matrices (via block-diagonality on the coordinates `> t`: a matrix supported on `≤ t`
  is `A₀ ⊗ₖ 1_{> t}`, whose inverse is `A₀⁻¹ ⊗ₖ 1_{> t}`).
* `DsAux_eq_Rs_bell_Rs`, `DsAux_*`: specialize `LAppWeightsDefA` to `refEnvYTagProjData`,
  `outAddr = .out`, `pTag = 1` (with `1 * op1 .out 1 = 1` since `TC.Lens.whole` is total).
* `tagBlockProj_tagCProjMid_eq_diag`, `tagBlockProj_tagPProjMid_eq_diag`: induction on `S`
  matching the diagonal indicator `S.filter (fun i => isSlotTagC P i (ω.2.2 i)) = U`.
* `braFO_mul_op1_of_ne`, `braFO_mul_tagCProj_of_ne`, `braFO_mul_tagPProj_of_ne`: entrywise from
  `braFO` (`LAppTestsLow`), using `Function.update_of_ne` and `TC.Lens.mul_op_apply_of_get`.
* `braFO_mul_Kt`, `braFO_mul_Bt`, `braFO_mul_Rs`: show `braFO s` intertwines the corresponding
  sums (`Lt`/`retSumAt`); transfer to inverses via `X * A = B * X → X * A⁻¹ = B⁻¹ * X` for
  invertible `A, B`; transfer to `ptAt` via `ptAt_apply`, `braFO_mul_op1_slotIn_self`, and
  vanishing of the absent-register projections (`Q^{I_s}` on the right of `braFO s`, `Q^{out}` on
  the left).

Private helpers go in the namespace `Indefinite.LApp.LAppWeightsDefAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Two-list weight parameters (`unequal.tex` lines 80–81) -/

section Params

/-- Outward-box normalized list length `y` (`c` when `π = true` so `B` goes outward, `β` when
`π = false` so `A` goes outward). -/
def outLen {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) : ℝ :=
  if π then LP.c else LP.β

/-- Weight strength `θ = λ / y` of `K_t` in the two-list low range. -/
def outTheta {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) : ℝ :=
  cs.lam / outLen LP π

theorem one_le_outLen {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    1 ≤ outLen LP π := by
  cases π <;> simp [outLen, LP.one_le_β, LP.one_le_c]

theorem outLen_pos {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    0 < outLen LP π :=
  lt_of_lt_of_le one_pos (one_le_outLen LP π)

theorem outTheta_pos {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    0 < outTheta LP π :=
  div_pos cs.lam_pos (outLen_pos LP π)

theorem outTheta_le_one {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    outTheta LP π ≤ 1 :=
  (div_le_one (outLen_pos LP π)).mpr (cs.lam_le_one.trans (one_le_outLen LP π))

theorem one_add_outTheta_div_le {cs : TC.LowConsts} {k : ℕ} (LP : TC.LowParams cs k) (π : Bool) :
    (1 + outTheta LP π) / outTheta LP π ≤ 2 / cs.lam * outLen LP π := by
  have hy := outLen_pos LP π
  have hl := cs.lam_pos
  have h1 := outTheta_le_one LP π
  have h2 : (1 + outTheta LP π) / outTheta LP π ≤ 2 / outTheta LP π :=
    div_le_div_of_nonneg_right (by linarith) (outTheta_pos LP π).le
  refine h2.trans_eq ?_
  simp only [outTheta]
  field_simp [hy.ne', hl.ne']

theorem one_add_lam_div_le {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    (1 + lam) / lam ≤ 2 / lam :=
  div_le_div_of_nonneg_right (by linarith) hl0.le

theorem one_add_lam_sq_le {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 + lam) ^ 2 ≤ 4 := by
  nlinarith

end Params

/-! ### `TagProjData` instances on `PsiCfg`, `RefEnv`, `MidCfg` and `RefEnvYCfg` -/

namespace LAppWeightsDefAux

private theorem diag_mul_op_one_of_isSome {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (pred : Ω → Bool)
    (hpres : ∀ ω, pred ω = true → (ℓ.get ω).isSome = true) :
    (Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0) * ℓ.op 1 =
      Matrix.diagonal fun ω => if pred ω then (1 : ℂ) else 0 := by
  ext ω ω'
  rw [Matrix.diagonal_mul]
  cases hω : ℓ.get ω with
  | none =>
    simp only [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hω, Option.elim_none, mul_zero,
      Matrix.diagonal_apply]
    split_ifs with heq hp
    · have := hpres ω hp; simp [hω] at this
    · rfl
    · rfl
  | some v =>
    have h1 : ℓ.op 1 ω ω' = if ω = ω' then 1 else 0 := by
      rw [TC.Lens.op_apply]
      cases hl : ℓ.link ω ω' with
      | none =>
        simp only [Option.elim_none]
        rw [if_neg]
        intro heq; subst heq
        have := (TC.Lens.link_eq_some_iff hℓ).mpr ⟨hω, hℓ.set_get ω v hω⟩
        rw [hl] at this; cases this
      | some p =>
        obtain ⟨p1, p2⟩ := p
        obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
        have hp1 : p1 = v := Option.some.inj (hg.symm.trans hω)
        subst hp1
        simp only [Option.elim_some]
        by_cases hp : p1 = p2
        · subst hp; rw [if_pos ((hℓ.set_get ω p1 hω).symm.trans hs)]; simp
        · rw [if_neg]
          · simp [hp]
          · intro heq; subst heq
            have h' := congrArg ℓ.get hs
            rw [hℓ.get_set, hω, Option.map_some] at h'
            exact hp (Option.some.inj h').symm
    rw [h1, Matrix.diagonal_apply]
    by_cases heq : ω = ω' <;> simp [heq]

private theorem inv_eq_of_intertwine {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {X : Matrix β α ℂ} {A : CMatrix α} {B : CMatrix β}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (h : X * A = B * X) :
    X * A⁻¹ = B⁻¹ * X :=
  calc X * A⁻¹
      = (B⁻¹ * B) * (X * A⁻¹) := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (B * X) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (X * A) * A⁻¹ := by rw [← h]
    _ = B⁻¹ * X := by
        rw [Matrix.mul_assoc B⁻¹ (X * A) A⁻¹, Matrix.mul_assoc X A A⁻¹, Matrix.mul_nonsing_inv A hA,
          Matrix.mul_one]

private theorem isUnit_of_pow_card_isUnit {α : Type*} [Fintype α] [Nonempty α] {x : ℂ}
    (h : IsUnit (x ^ Fintype.card α)) : IsUnit x :=
  isUnit_iff_ne_zero.mpr fun hx =>
    h.ne_zero (by rw [hx, zero_pow Fintype.card_ne_zero])

private theorem one_kronecker_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : CMatrix β) :
    ((1 : CMatrix α) ⊗ₖ M)⁻¹ = (1 : CMatrix α) ⊗ₖ M⁻¹ := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · ext ⟨a, _⟩ _; exact hE.elim a
  · by_cases hM : IsUnit M.det
    · refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv M hM,
        Matrix.one_kronecker_one]
    · have hdet : ¬ IsUnit ((1 : CMatrix α) ⊗ₖ M).det := by
        rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
        intro hu
        exact hM (isUnit_of_pow_card_isUnit hu)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.kronecker_zero]

private theorem kronecker_sub_right {α β : Type*} (A : CMatrix α) (B C : CMatrix β) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext p q; simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem kronecker_sum_right {α β ι : Type*} (A : CMatrix α) (s : Finset ι)
    (f : ι → CMatrix β) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem bellAt_eq_sum_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        ℛ.op1 a (Matrix.single x y 1) * ℛ.op1 b (Matrix.single x y 1) := by
  have hbp : LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        Matrix.single x y (1 : ℂ) ⊗ₖ Matrix.single x y (1 : ℂ) := by
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply,
      smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
    by_cases hx : x1 = x2
    · by_cases hy : y1 = y2
      · subst hx; subst hy
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x1]
        · rw [Finset.sum_eq_single y1]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ y1) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ x1) h
      · rw [if_neg fun h => hy h.2]
        have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            by_cases h1 : a = x1 ∧ b = y1
            · rw [if_pos h1, if_neg (fun hh => hy (h1.2.symm.trans hh.2)), mul_zero]
            · rw [if_neg h1, zero_mul]
        rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · rw [if_pos h1, if_neg (fun hh => hx (h1.1.symm.trans hh.1)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [TC.Regs.bellAt, hbp, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op2_sum]
  exact Finset.sum_congr rfl fun y _ => (ℛ.op1_mul_op1 hab _ _).symm

private theorem cfg_bellAt_of_ne_out {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {a b : TC.Addr L} (ha : a ≠ .out) (hb : b ≠ .out) :
    (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)).bellAt a b =
      (1 : CMatrix X) ⊗ₖ (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt a b :=
  TC.Regs.cfg_op2_of_ne_out oL rL hoL hrL ha hb (LC.bellProj (TC.Dat k))

private theorem cfg_ptAt_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {a : TC.Addr L} (ha : a ≠ .out)
    (M : CMatrix (R × TC.Env L Lab)) :
    (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)).ptAt a ((1 : CMatrix X) ⊗ₖ M) =
      (1 : CMatrix X) ⊗ₖ (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).ptAt a M := by
  rw [TC.Regs.ptAt_apply, TC.Regs.ptAt_apply]
  simp only [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ha]
  rw [show (1 : CMatrix (TC.Cfg X R L Lab)) -
        (1 : CMatrix X) ⊗ₖ (TC.Regs.refEnv rL hrL).op1 a 1 =
      (1 : CMatrix X) ⊗ₖ (1 - (TC.Regs.refEnv rL hrL).op1 a 1) by
    rw [kronecker_sub_right, Matrix.one_kronecker_one]]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← kronecker_sum_right]
  rw [← Matrix.kronecker_add]

private theorem cfg_avAt_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {a : TC.Addr L} (ha : a ≠ .out)
    (M : CMatrix (R × TC.Env L Lab)) :
    (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)).avAt a ((1 : CMatrix X) ⊗ₖ M) =
      (1 : CMatrix X) ⊗ₖ (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).avAt a M := by
  rw [TC.Regs.avAt_apply, TC.Regs.avAt_apply]
  simp only [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ha]
  rw [show (1 : CMatrix (TC.Cfg X R L Lab)) -
        (1 : CMatrix X) ⊗ₖ (TC.Regs.refEnv rL hrL).op1 a 1 =
      (1 : CMatrix X) ⊗ₖ (1 - (TC.Regs.refEnv rL hrL).op1 a 1) by
    rw [kronecker_sub_right, Matrix.one_kronecker_one]]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← kronecker_sum_right,
    ← Matrix.kronecker_smul, ← Matrix.kronecker_add]

private theorem weightB_commute_of_commute {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (tagP : Fin L → CMatrix Ω) (outSlots : Finset (Fin L))
    (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) {X : CMatrix Ω}
    (hP : ∀ j, Commute X (tagP j)) (hR : ∀ A, Commute X (ℛ.op1 .ref A))
    (hbell : ∀ j, j ∈ outSlots.filter (· < t) ∨ j = t → Commute X (ℛ.bellAt .ref (.slotIn j))) :
    Commute X (weightB ℛ tagP outSlots θ D₀ t) := by
  have hK : Commute X (weightK ℛ tagP outSlots θ t) :=
    commute_nonsing_inv ((Commute.one_right X).add_right
      ((Commute.sum_right _ _ _ fun j hj =>
        (hP j).mul_right (hbell j (Or.inl hj))).smul_right _))
  have hD : Commute X (ℛ.op1 .ref D₀)ᴴ := by rw [ℛ.op1_conjTranspose]; exact hR D₀ᴴ
  have hLt : Commute X (weightL ℛ tagP t) := (hP t).mul_right (hbell t (Or.inr rfl))
  exact (((hD.mul_right hK).mul_right hLt).mul_right hK).mul_right (hR D₀)

private theorem weightRAt_commute_of_parts {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (tagC : Fin L → CMatrix Ω) (retSlots : Finset (Fin L))
    (cAddr : TC.Addr L) (s : Fin L) (lam : ℝ) {X : CMatrix Ω}
    (hC : ∀ i ∈ retSlots.filter (· < s), Commute X (tagC i))
    (hc : ∀ A, Commute X (ℛ.op1 cAddr A))
    (hbell : ∀ i ∈ retSlots.filter (· < s), Commute X (ℛ.bellAt cAddr (.slotIn i))) :
    Commute X (weightRAt ℛ tagC retSlots cAddr s lam) := by
  have hK : Commute X (bellResolventAt ℛ tagC retSlots cAddr s lam) :=
    commute_nonsing_inv ((Commute.one_right X).add_right
      ((Commute.sum_right _ _ _ fun i hi => (hC i hi).mul_right (hbell i hi)).smul_right _))
  change X * ℛ.ptAt cAddr _ = ℛ.ptAt cAddr _ * X
  rw [← ℛ.ptAt_mul_left hc, ← ℛ.ptAt_mul_right hc, hK.eq]

private theorem weightEAt_eq_zero_of_tagP_mul_tagC {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (hT : TagProjData ℛ) (retSlots : Finset (Fin L))
    (cAddr outAddr : TC.Addr L) (s : Fin L) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (h0 : hT.tagP s * hT.tagC s = 0) :
    weightEAt ℛ hT.tagC retSlots cAddr outAddr (hT.tagP s) s lam E₀ = 0 := by
  calc weightEAt ℛ hT.tagC retSlots cAddr outAddr (hT.tagP s) s lam E₀
      = hT.tagP s * (hT.tagC s *
          weightEAt ℛ hT.tagC retSlots cAddr outAddr (hT.tagP s) s lam E₀) := by
        rw [tagC_mul_weightEAt ℛ retSlots hT (hT.tagP_commute_tagC s) s lam E₀,
          pTag_mul_weightEAt ℛ retSlots hT (hT.tagP_mul_self s) (hT.tagP_commute_tagC s)
            (hT.tagP_commute_op1 s) s lam E₀]
    _ = 0 := by rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]

private theorem isUnit_erase_of_isUnit_retSum_env {R Lab : Type*} [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {L k : ℕ} [TC.HasData Lab k]
    (o_tag : Fin L → Option Lab → Bool) (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (hnone : ∀ t, o_tag t none = false)
    (tagC : Fin L → CMatrix (R × TC.Env L Lab))
    (htagC : ∀ i, tagC i = Matrix.diagonal fun q => if o_tag i (q.2 i) then 1 else 0)
    (retSlots : Finset (Fin L)) (s t : Fin L) (lam : ℝ)
    (hct : Commute (tagC t) ((TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn t)))
    (hA : IsUnit (1 + (lam : ℂ) •
      ∑ i ∈ retSlots.filter (· < s),
        tagC i * (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn i)).det) :
    IsUnit (1 + (lam : ℂ) •
      ∑ i ∈ (retSlots.filter (· < s)).erase t,
        tagC i * (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn i)).det := by
  set ℛ := TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)
  set S := retSlots.filter (· < s)
  set A := 1 + (lam : ℂ) • ∑ i ∈ S, tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)
  set B := 1 + (lam : ℂ) • ∑ i ∈ S.erase t, tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)
  by_cases htS : t ∈ S
  · by_contra hB
    have hker : ∃ v : R × TC.Env L Lab → ℂ, v ≠ 0 ∧ B *ᵥ v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rwa [isUnit_iff_ne_zero, not_not] at hB)
    obtain ⟨v, hv0, hBv⟩ := hker
    have hex0 : ∃ q₀, v q₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨q₀, hq₀⟩ := hex0
    let x₀ : Option Lab := q₀.2 t
    let upd : R × TC.Env L Lab → Option Lab → R × TC.Env L Lab :=
      fun q o => (q.1, Function.update q.2 t o)
    let w : R × TC.Env L Lab → ℂ := fun q => if q.2 t = none then v (upd q x₀) else 0
    have hw0 : w ≠ 0 := by
      intro hw
      have h1 := congrFun hw (upd q₀ none)
      have h2 : upd (upd q₀ none) x₀ = q₀ := by
        rcases q₀ with ⟨r, e⟩
        simp [upd, x₀, Function.update_idem, Function.update_eq_self]
      have h1' : v q₀ = 0 := by
        dsimp only [w] at h1
        rw [if_pos (by simp [upd]), h2] at h1
        exact h1
      exact hq₀ h1'
    have hact : ∀ (M : CMatrix (R × TC.Env L Lab)),
        (∀ q₁ q₂, M q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t) →
        (∀ q₁ q₂, q₁.2 t = q₂.2 t → M (upd q₁ x₀) (upd q₂ x₀) = M q₁ q₂) →
        ∀ q, (M *ᵥ w) q = if q.2 t = none then (M *ᵥ v) (upd q x₀) else 0 := by
      intro M hpres hinv q
      by_cases hqt : q.2 t = none
      · rw [if_pos hqt]
        simp only [Matrix.mulVec, dotProduct]
        have hL : ∑ q', M q q' * w q' =
            ∑ q' ∈ Finset.univ.filter (fun q' => q'.2 t = none), M q q' * v (upd q' x₀) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q' => q'.2 t = none)]
          have hz : ∑ q' ∈ Finset.univ.filter (fun q' => ¬ q'.2 t = none), M q q' * w q' = 0 :=
            Finset.sum_eq_zero fun q' hq' => by simp [w, (Finset.mem_filter.mp hq').2]
          rw [hz, add_zero]
          exact Finset.sum_congr rfl fun q' hq' => by simp [w, (Finset.mem_filter.mp hq').2]
        have hR : ∑ q', M (upd q x₀) q' * v q' =
            ∑ q' ∈ Finset.univ.filter (fun q' => q'.2 t = x₀), M (upd q x₀) q' * v q' := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q' _ hq' => ?_
          have hne : (upd q x₀).2 t ≠ q'.2 t := by
            simp only [upd, Function.update_self]
            exact fun h => hq' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
          have h0 : M (upd q x₀) q' = 0 := by by_contra hn; exact hne (hpres _ _ hn)
          simp [h0]
        rw [hL, hR]
        refine Finset.sum_bij (fun q' _ => upd q' x₀) ?_ ?_ ?_ ?_
        · intro q' _; simp [upd]
        · intro q₁ h₁ q₂ h₂ heq
          have h1t : q₁.2 t = none := (Finset.mem_filter.mp h₁).2
          have h2t : q₂.2 t = none := (Finset.mem_filter.mp h₂).2
          rcases q₁ with ⟨r₁, e₁⟩; rcases q₂ with ⟨r₂, e₂⟩
          simp only [upd, Prod.mk.injEq] at heq
          refine Prod.ext heq.1 (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact h1t.trans h2t.symm
          · have := congrFun heq.2 j; simpa [Function.update_of_ne hjt] using this
        · intro q' hq'
          refine ⟨upd q' none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [upd]⟩, ?_⟩
          rcases q' with ⟨r', e'⟩
          have hxt : e' t = x₀ := (Finset.mem_filter.mp hq').2
          simp [upd, hxt, Function.update_idem]
        · intro q' hq'
          rw [hinv q q' (hqt.trans (Finset.mem_filter.mp hq').2.symm)]
      · rw [if_neg hqt]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q' _ => ?_
        by_cases hq't : q'.2 t = none
        · have h0 : M q q' = 0 := by by_contra hn; exact hqt ((hpres q q' hn).trans hq't)
          simp [h0]
        · simp [w, hq't]
    have hterm_pres : ∀ i ∈ S.erase t, ∀ q₁ q₂,
        (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t := by
      intro i hi q₁ q₂ hne
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have hst : t ≠ s := ne_of_lt (Finset.mem_filter.mp htS).2
      rw [htagC i, Matrix.diagonal_mul] at hne
      have hb : ℛ.bellAt (.slotIn s) (.slotIn i) q₁ q₂ ≠ 0 := fun hz => by simp [hz] at hne
      rw [TC.Regs.bellAt, TC.Regs.op2_apply] at hb
      cases hlk : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link q₁ q₂ with
      | none => simp [hlk] at hb
      | some p =>
        have hset := ((TC.Lens.link_eq_some_iff
          (ℛ.pair_lawful (fun h => his (TC.Addr.slotIn.inj h).symm))).mp hlk).2
        rw [← hset]
        simp only [TC.Lens.pair]
        split_ifs
        · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
            Function.update_of_ne hst, Function.update_of_ne hit.symm]
        · rfl
    have hterm_inv : ∀ i ∈ S.erase t, ∀ q₁ q₂, q₁.2 t = q₂.2 t →
        (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) (upd q₁ x₀) (upd q₂ x₀) =
          (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ := by
      intro i hi q₁ q₂ hq12
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have hst : t ≠ s := ne_of_lt (Finset.mem_filter.mp htS).2
      rw [htagC i, Matrix.diagonal_mul, Matrix.diagonal_mul]
      have hti : (upd q₁ x₀).2 i = q₁.2 i := Function.update_of_ne hit x₀ q₁.2
      rw [hti]
      congr 1
      have hget_s : ∀ q, (ℛ.lens (.slotIn s)).get (upd q x₀) = (ℛ.lens (.slotIn s)).get q :=
        fun q => by simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
          TC.Lens.pi, upd, Function.update_of_ne hst.symm]
      have hget_i : ∀ q, (ℛ.lens (.slotIn i)).get (upd q x₀) = (ℛ.lens (.slotIn i)).get q :=
        fun q => by simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
          TC.Lens.pi, upd, Function.update_of_ne hit]
      have hset_eq : ∀ q p,
          ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set (upd q x₀) p =
            upd (((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set q p) x₀ := by
        intro q p
        simp only [TC.Lens.pair, hget_s, hget_i]
        split_ifs
        · rcases q with ⟨r, e⟩
          refine Prod.ext rfl (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt
            simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
              upd, Function.update_of_ne hst, Function.update_of_ne hit.symm]
          · by_cases hjs : j = s <;> by_cases hji : j = i
            · subst hjs; exact absurd hji his.symm
            · subst hjs
              simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne his.symm, Function.update_of_ne hst.symm,
                Function.update_of_ne hit]
            · subst hji
              simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne hjs, Function.update_of_ne hit]
            · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne hjs, Function.update_of_ne hji, Function.update_of_ne hjt]
        · rfl
      have hlink : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link (upd q₁ x₀) (upd q₂ x₀) =
          ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link q₁ q₂ := by
        simp only [TC.Lens.link]
        have hgp : ∀ q, ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get (upd q x₀) =
            ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q := fun q => by
          simp only [TC.Lens.pair, hget_s, hget_i]
        rw [hgp, hgp]
        cases h1 : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q₁ <;>
          cases h2 : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q₂ <;>
          try rfl
        rename_i a b
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          rw [hset_eq q₁ b] at h
          have h1t : (((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set q₁ b).2 t = q₁.2 t := by
            simp only [TC.Lens.pair]
            split_ifs
            · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                Function.update_of_ne hst, Function.update_of_ne hit.symm]
            · rfl
          have hf := congrArg Prod.fst h
          have hs := congrArg Prod.snd h
          refine Prod.ext hf (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact h1t.trans hq12
          · have := congrFun hs j; simpa [upd, Function.update_of_ne hjt] using this
        · intro h; rw [hset_eq q₁ b, h]
      simp only [TC.Regs.bellAt, TC.Regs.op2_apply, hlink]
    have hB_pres : ∀ q₁ q₂, B q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t := by
      intro q₁ q₂ hne
      by_contra hqt
      apply hne
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      have h1 : q₁ ≠ q₂ := fun h => hqt (by rw [h])
      have hs0 : ∑ i ∈ S.erase t, (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ = 0 :=
        Finset.sum_eq_zero fun i hi => by
          by_contra hn; exact hqt (hterm_pres i hi q₁ q₂ hn)
      simp [h1, hs0]
    have hB_inv : ∀ q₁ q₂, q₁.2 t = q₂.2 t → B (upd q₁ x₀) (upd q₂ x₀) = B q₁ q₂ := by
      intro q₁ q₂ hq12
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      have heq_iff : upd q₁ x₀ = upd q₂ x₀ ↔ q₁ = q₂ := by
        constructor
        · intro h
          rcases q₁ with ⟨r₁, e₁⟩; rcases q₂ with ⟨r₂, e₂⟩
          simp only [upd, Prod.mk.injEq] at h
          refine Prod.ext h.1 (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact hq12
          · have := congrFun h.2 j; simpa [Function.update_of_ne hjt] using this
        · intro h; rw [h]
      rw [if_congr heq_iff rfl rfl]
      congr 2
      exact Finset.sum_congr rfl fun i hi => hterm_inv i hi q₁ q₂ hq12
    have hBw : B *ᵥ w = 0 := by
      funext q
      rw [hact B hB_pres hB_inv q]
      split_ifs
      · rw [hBv]; rfl
      · rfl
    have hAB_w : (A - B) *ᵥ w = 0 := by
      have hsub : A - B = (lam : ℂ) • (tagC t * ℛ.bellAt (.slotIn s) (.slotIn t)) := by
        simp only [A, B]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.add_sum_erase S _ htS,
          add_sub_cancel_right]
      have htw : tagC t *ᵥ w = 0 := by
        funext q
        rw [htagC t, Matrix.mulVec_diagonal]
        by_cases hqt : q.2 t = none
        · simp [hqt, hnone t]
        · simp [w, hqt]
      rw [hsub, Matrix.smul_mulVec, hct.eq, ← Matrix.mulVec_mulVec, htw, Matrix.mulVec_zero,
        smul_zero]
    have hAw : A *ᵥ w = 0 := by
      rw [← sub_add_cancel A B, Matrix.add_mulVec, hAB_w, hBw, add_zero]
    have hAw' := congrArg (fun u => A⁻¹ *ᵥ u) hAw
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hAw'
    exact hw0 hAw'
  · have hBA : B = A := by simp only [B, A, Finset.erase_eq_of_notMem htS]
    rwa [hBA]

/-! #### Support closure `LC.SuppLE` on `LC.Ref k × LowEnv P k κ` -/

private abbrev EnvLo {L k : ℕ} {κ : Type} (t : Fin L) : Type :=
  {j : Fin L // (j : ℕ) < (t : ℕ) + 1} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)

private abbrev EnvHi {L k : ℕ} {κ : Type} (t : Fin L) : Type :=
  {j : Fin L // (t : ℕ) + 1 ≤ (j : ℕ)} → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)

private def envSplitEquiv {L k : ℕ} {κ : Type} (t : Fin L) :
    (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) ≃
      (LC.Ref k × EnvLo (k := k) (κ := κ) t) × EnvHi (k := k) (κ := κ) t where
  toFun q := ((q.1, fun j => q.2 j.1), fun j => q.2 j.1)
  invFun p := (p.1.1, fun j => if hj : (j : ℕ) < (t : ℕ) + 1 then p.1.2 ⟨j, hj⟩ else p.2 ⟨j, not_lt.mp hj⟩)
  left_inv q := by
    rcases q with ⟨r, e⟩; ext <;> simp only [Prod.mk.injEq, true_and]
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨⟨r, lo⟩, hi⟩
    refine Prod.ext (Prod.ext rfl (funext fun j => dif_pos j.2))
      (funext fun j => dif_neg (not_lt.mpr j.2))

private def IsSuppLE {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    (M : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))) : Prop :=
  ∀ r₁ r₂ (e₁ e₂ : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
    M (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        M (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0

private theorem isSuppLE_iff_exists_kron {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (t : Fin L) (M : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))) :
    IsSuppLE t M ↔ ∃ M₀ : CMatrix (LC.Ref k × EnvLo (k := k) (κ := κ) t),
      M = Matrix.reindex (envSplitEquiv t).symm (envSplitEquiv t).symm
        (M₀ ⊗ₖ (1 : CMatrix (EnvHi (k := k) (κ := κ) t))) := by
  constructor
  · intro hM
    refine ⟨Matrix.of fun p₁ p₂ =>
      M (p₁.1, fun j => if hj : (j : ℕ) < (t : ℕ) + 1 then p₁.2 ⟨j, hj⟩ else none)
        (p₂.1, fun j => if hj : (j : ℕ) < (t : ℕ) + 1 then p₂.2 ⟨j, hj⟩ else none), ?_⟩
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    have hhi : (envSplitEquiv t (r₁, e₁)).2 = (envSplitEquiv t (r₂, e₂)).2 ↔
        ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j :=
      ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j.1 j.2⟩
    rw [hM r₁ r₂ e₁ e₂]
    by_cases h : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
    · rw [if_pos h, if_pos (hhi.mpr h), mul_one]
      congr 1 <;> (refine Prod.ext rfl (funext fun j => ?_); by_cases hj : (j : ℕ) < (t : ℕ) + 1 <;> simp [hj, envSplitEquiv])
    · rw [if_neg h, if_neg (mt hhi.mp h), mul_zero]
  · rintro ⟨M₀, rfl⟩ r₁ r₂ e₁ e₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hhi : (envSplitEquiv t (r₁, e₁)).2 = (envSplitEquiv t (r₂, e₂)).2 ↔
        ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j :=
      ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j.1 j.2⟩
    by_cases h : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
    · have h2 : (envSplitEquiv t (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)).2 =
          (envSplitEquiv t (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)).2 :=
        funext fun j => by
          dsimp only [envSplitEquiv, Equiv.coe_fn_mk]
          rw [if_neg (not_lt.mpr j.2), if_neg (not_lt.mpr j.2)]
      rw [if_pos h, if_pos (hhi.mpr h), if_pos h2, mul_one, mul_one]
      congr 1
      · refine Prod.ext rfl (funext fun j => ?_)
        dsimp only [envSplitEquiv, Equiv.coe_fn_mk]; exact (if_pos j.2).symm
      · refine Prod.ext rfl (funext fun j => ?_)
        dsimp only [envSplitEquiv, Equiv.coe_fn_mk]; exact (if_pos j.2).symm
    · rw [if_neg h, if_neg (mt hhi.mp h), mul_zero]

private theorem reindex_inv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : CMatrix α) :
    (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
  have hdet : (Matrix.reindex e e M).det = M.det := Matrix.det_reindex_self e M
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    ext a b
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : ∑ i : α, M (e.symm a) i * M⁻¹ i (e.symm b) = (M * M⁻¹) (e.symm a) (e.symm b) := rfl
    rw [Equiv.sum_comp e.symm (fun i => M (e.symm a) i * M⁻¹ i (e.symm b)), hmul,
      Matrix.mul_nonsing_inv M hM, Matrix.one_apply]
    simp [e.symm.injective.eq_iff]
  · have hM' : ¬ IsUnit (Matrix.reindex e e M).det := by rwa [hdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM', Matrix.nonsing_inv_apply_not_isUnit _ hM]
    ext a b; rfl

private theorem kronecker_one_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : CMatrix α) :
    (M ⊗ₖ (1 : CMatrix β))⁻¹ = M⁻¹ ⊗ₖ (1 : CMatrix β) := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv M hM, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · rcases isEmpty_or_nonempty β with hE | hNE
    · ext ⟨_, b⟩ _; exact hE.elim b
    · have hdet : ¬ IsUnit (M ⊗ₖ (1 : CMatrix β)).det := by
        rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
        intro hu
        exact hM (isUnit_iff_ne_zero.mpr fun hx =>
          hu.ne_zero (by rw [hx, zero_pow Fintype.card_ne_zero]))
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.zero_kronecker]

private theorem isSuppLE_one {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L) :
    IsSuppLE (k := k) (κ := κ) t 1 := by
  classical
  rw [isSuppLE_iff_exists_kron]
  refine ⟨(1 : CMatrix (LC.Ref k × EnvLo (k := k) (κ := κ) t)), ?_⟩
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : p = q ↔ (envSplitEquiv t p).1 = (envSplitEquiv t q).1 ∧
      (envSplitEquiv t p).2 = (envSplitEquiv t q).2 :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => (envSplitEquiv t).injective (Prod.ext h1 h2)⟩
  by_cases h1 : (envSplitEquiv t p).1 = (envSplitEquiv t q).1 <;>
    by_cases h2 : (envSplitEquiv t p).2 = (envSplitEquiv t q).2 <;>
    simp [hiff, h1, h2]

private theorem isSuppLE_add {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    {A B : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) (hB : IsSuppLE t B) : IsSuppLE t (A + B) := by
  rw [isSuppLE_iff_exists_kron] at hA hB ⊢
  obtain ⟨A₀, rfl⟩ := hA; obtain ⟨B₀, rfl⟩ := hB
  exact ⟨A₀ + B₀, by ext p q; simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, add_mul]⟩

private theorem isSuppLE_sub {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    {A B : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) (hB : IsSuppLE t B) : IsSuppLE t (A - B) := by
  rw [isSuppLE_iff_exists_kron] at hA hB ⊢
  obtain ⟨A₀, rfl⟩ := hA; obtain ⟨B₀, rfl⟩ := hB
  exact ⟨A₀ - B₀, by ext p q; simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, sub_mul]⟩

private theorem isSuppLE_smul {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    (c : ℂ) {A : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) : IsSuppLE t (c • A) := by
  rw [isSuppLE_iff_exists_kron] at hA ⊢
  obtain ⟨A₀, rfl⟩ := hA
  exact ⟨c • A₀, by ext p q; simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_assoc]⟩

private theorem isSuppLE_mul {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    {A B : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) (hB : IsSuppLE t B) : IsSuppLE t (A * B) := by
  rw [isSuppLE_iff_exists_kron] at hA hB ⊢
  obtain ⟨A₀, rfl⟩ := hA; obtain ⟨B₀, rfl⟩ := hB
  refine ⟨A₀ * B₀, ?_⟩
  rw [← Matrix.mul_one (1 : CMatrix (EnvHi (k := k) (κ := κ) t)), Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  have h := Equiv.sum_comp (envSplitEquiv t).symm
    (fun x => (A₀ ⊗ₖ (1 : CMatrix (EnvHi (k := k) (κ := κ) t))) ((envSplitEquiv t) p) ((envSplitEquiv t) x) *
      (B₀ ⊗ₖ (1 : CMatrix (EnvHi (k := k) (κ := κ) t))) ((envSplitEquiv t) x) ((envSplitEquiv t) q))
  simpa only [Equiv.apply_symm_apply, Equiv.symm_symm] using h.symm

private theorem isSuppLE_sum {L k : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    (s : Finset ι) {f : ι → CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hf : ∀ i ∈ s, IsSuppLE t (f i)) : IsSuppLE t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isSuppLE_iff_exists_kron]
    exact ⟨0, by ext p q; simp [Matrix.reindex_apply]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSuppLE_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isSuppLE_conjTranspose {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    {A : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) : IsSuppLE t Aᴴ := by
  classical
  rw [isSuppLE_iff_exists_kron] at hA ⊢
  obtain ⟨A₀, rfl⟩ := hA
  refine ⟨A₀ᴴ, ?_⟩
  ext p q
  rw [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.one_apply, star_mul, mul_comm]
  by_cases h : (envSplitEquiv t p).2 = (envSplitEquiv t q).2
  · simp [h]
  · simp [h, Ne.symm h]

private theorem isSuppLE_inv {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t : Fin L}
    {A : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE t A) : IsSuppLE t A⁻¹ := by
  classical
  rw [isSuppLE_iff_exists_kron] at hA ⊢
  obtain ⟨A₀, rfl⟩ := hA
  refine ⟨A₀⁻¹, ?_⟩
  convert (reindex_inv (envSplitEquiv t).symm
      (A₀ ⊗ₖ (1 : CMatrix (EnvHi (k := k) (κ := κ) t)))).trans
    (congrArg (Matrix.reindex (envSplitEquiv t).symm (envSplitEquiv t).symm)
      (kronecker_one_inv A₀))

private theorem isSuppLE_mono {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {s t : Fin L}
    (hst : s ≤ t) {A : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))}
    (hA : IsSuppLE s A) : IsSuppLE t A := by
  intro r₁ r₂ e₁ e₂
  have hst' : (s : ℕ) + 1 ≤ (t : ℕ) + 1 := Nat.add_le_add_right hst 1
  by_cases hhi : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos hhi, hA r₁ r₂ e₁ e₂,
      hA r₁ r₂ (fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
        (fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)]
    refine if_congr ?_ ?_ rfl
    · constructor
      · intro h j hj
        by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · simp [hlt, h j hj]
        · simp [hlt]
      · intro h j hj
        by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · have := h j hj; simpa [hlt] using this
        · exact hhi j (not_lt.mp hlt)
    · congr 1
      · refine Prod.ext rfl (funext fun j => ?_)
        by_cases hlt : (j : ℕ) < (s : ℕ) + 1
        · simp [hlt, lt_of_lt_of_le hlt hst']
        · simp [hlt]
      · refine Prod.ext rfl (funext fun j => ?_)
        by_cases hlt : (j : ℕ) < (s : ℕ) + 1
        · simp [hlt, lt_of_lt_of_le hlt hst']
        · simp [hlt]
  · rw [if_neg hhi, hA r₁ r₂ e₁ e₂, if_neg]
    intro h; apply hhi; intro j hj; exact h j (hst'.trans hj)

private theorem isSuppLE_pi_op {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {j : Fin L} (hjt : j ≤ t) (ℓ : TC.Lens (Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (TC.Dat k))
    (M : CMatrix (TC.Dat k)) :
    IsSuppLE t ((1 : CMatrix (LC.Ref k)) ⊗ₖ (TC.Lens.pi j ℓ).op M) := by
  intro r₁ r₂ e₁ e₂
  have hjlt : (j : ℕ) < (t : ℕ) + 1 := Nat.lt_succ_of_le hjt
  let tr : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
    fun e i => if (i : ℕ) < (t : ℕ) + 1 then e i else none
  have htrj : ∀ e, tr e j = e j := fun e => if_pos hjlt
  have hlink_eq : ∀ (a b : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
      (∀ i : Fin L, (t : ℕ) + 1 ≤ (i : ℕ) → a i = b i) →
      (TC.Lens.pi j ℓ).link a b = (TC.Lens.pi j ℓ).link (tr a) (tr b) := by
    intro a b hhi
    simp only [TC.Lens.link, TC.Lens.pi, htrj]
    cases h1 : ℓ.get (a j) <;> cases h2 : ℓ.get (b j) <;> try rfl
    rename_i u v
    simp only [Option.bind_some]
    refine if_congr ?_ rfl rfl
    constructor
    · intro heq; funext i
      by_cases hij : i = j
      · subst hij; simpa [htrj] using congrFun heq i
      · simp only [Function.update_of_ne hij, tr]
        split_ifs
        · simpa [Function.update_of_ne hij] using congrFun heq i
        · rfl
    · intro heq; funext i
      by_cases hij : i = j
      · subst hij; simpa [htrj] using congrFun heq i
      · simp only [Function.update_of_ne hij]
        by_cases hi : (i : ℕ) < (t : ℕ) + 1
        · have h' := congrFun heq i
          rw [Function.update_of_ne hij] at h'
          simpa only [tr, hi, ↓reduceIte] using h'
        · exact hhi i (not_lt.mp hi)
  have hlink_none : ∀ (a b : TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
      (¬ ∀ i : Fin L, (t : ℕ) + 1 ≤ (i : ℕ) → a i = b i) →
      (TC.Lens.pi j ℓ).link a b = none := by
    intro a b hne
    simp only [TC.Lens.link, TC.Lens.pi]
    cases h1 : ℓ.get (a j) <;> cases h2 : ℓ.get (b j) <;> try rfl
    simp only [Option.bind_some]
    refine if_neg fun heq => hne fun i hi => ?_
    have hij : i ≠ j := fun h => by subst h; omega
    have := congrFun heq i
    simpa [Function.update_of_ne hij] using this
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply]
  by_cases hhi : ∀ i : Fin L, (t : ℕ) + 1 ≤ (i : ℕ) → e₁ i = e₂ i
  · rw [if_pos hhi, hlink_eq e₁ e₂ hhi]
  · rw [if_neg hhi, hlink_none e₁ e₂ hhi]; simp

private def addrLE {L : ℕ} (t : Fin L) : TC.Addr L → Prop
  | .ref => True
  | .slotIn j => j ≤ t
  | .slotOut j => j ≤ t
  | .out => True

private theorem isSuppLE_op1 {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {a : TC.Addr L} (ha : addrLE t a) (M : CMatrix (TC.Dat k)) :
    IsSuppLE t ((refEnvRegs L k κ).op1 a M) := by
  cases a with
  | out =>
    intro r₁ r₂ e₁ e₂
    have h0 : (refEnvRegs L k κ).op1 TC.Addr.out M = 0 := by
      ext p q
      simp [refEnvRegs, TC.Regs.refEnv, TC.Regs.op1_apply, TC.refEnvLens, TC.Lens.op_apply,
        TC.Lens.link, TC.Lens.empty]
    simp [h0]
  | ref =>
    intro r₁ r₂ e₁ e₂
    rw [refEnvRegs, TC.Regs.refEnv_op1_ref]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
    · rw [if_pos h]
      by_cases he : e₁ = e₂
      · subst he; simp
      · have he' : (fun j : Fin L => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none) ≠
            (fun j : Fin L => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none) := by
          intro heq; apply he; funext j
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · have h' := congrFun heq j; simp only [hj, ↓reduceIte] at h'; exact h'
          · exact h j (not_lt.mp hj)
        rw [if_neg he, if_neg he']
    · rw [if_neg h]
      have he : e₁ ≠ e₂ := fun heq => h fun j _ => by rw [heq]
      simp [he]
  | slotIn j =>
    rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
    exact isSuppLE_pi_op t ha _ M
  | slotOut j =>
    rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
    exact isSuppLE_pi_op t ha _ M

private theorem isSuppLE_tagPProjEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {j t : Fin P.L} (hjt : j ≤ t) :
    IsSuppLE t (tagPProjEnv P k κ j) := by
  intro r₁ r₂ e₁ e₂
  have hjlt : (j : ℕ) < (t : ℕ) + 1 := Nat.lt_succ_of_le hjt
  simp only [tagPProjEnv, Matrix.diagonal_apply]
  by_cases hhi : ∀ i : Fin P.L, (t : ℕ) + 1 ≤ (i : ℕ) → e₁ i = e₂ i
  · rw [if_pos hhi]
    have he_iff : (r₁, e₁) = (r₂, e₂) ↔
        (r₁, fun i : Fin P.L => if (i : ℕ) < (t : ℕ) + 1 then e₁ i else none) =
        (r₂, fun i : Fin P.L => if (i : ℕ) < (t : ℕ) + 1 then e₂ i else none) := by
      simp only [Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun h => funext fun i => by rw [h], fun h => funext fun i => ?_⟩
      by_cases hi : (i : ℕ) < (t : ℕ) + 1
      · have := congrFun h i; simpa [hi] using this
      · exact hhi i (not_lt.mp hi)
    rw [if_congr he_iff rfl rfl]
    simp only [hjlt, ↓reduceIte]
  · rw [if_neg hhi, if_neg]
    intro heq; apply hhi; intro i _; exact congrFun (Prod.mk.inj heq).2 i

private theorem isSuppLE_tagCProjEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {j t : Fin P.L} (hjt : j ≤ t) :
    IsSuppLE t (tagCProjEnv P k κ j) := by
  intro r₁ r₂ e₁ e₂
  have hjlt : (j : ℕ) < (t : ℕ) + 1 := Nat.lt_succ_of_le hjt
  simp only [tagCProjEnv, Matrix.diagonal_apply]
  by_cases hhi : ∀ i : Fin P.L, (t : ℕ) + 1 ≤ (i : ℕ) → e₁ i = e₂ i
  · rw [if_pos hhi]
    have he_iff : (r₁, e₁) = (r₂, e₂) ↔
        (r₁, fun i : Fin P.L => if (i : ℕ) < (t : ℕ) + 1 then e₁ i else none) =
        (r₂, fun i : Fin P.L => if (i : ℕ) < (t : ℕ) + 1 then e₂ i else none) := by
      simp only [Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun h => funext fun i => by rw [h], fun h => funext fun i => ?_⟩
      by_cases hi : (i : ℕ) < (t : ℕ) + 1
      · have := congrFun h i; simpa [hi] using this
      · exact hhi i (not_lt.mp hi)
    rw [if_congr he_iff rfl rfl]
    simp only [hjlt, ↓reduceIte]
  · rw [if_neg hhi, if_neg]
    intro heq; apply hhi; intro i _; exact congrFun (Prod.mk.inj heq).2 i

private theorem isSuppLE_bellAt {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {a b : TC.Addr L} (hab : a ≠ b) (ha : addrLE t a) (hb : addrLE t b) :
    IsSuppLE t ((refEnvRegs L k κ).bellAt a b) := by
  rw [bellAt_eq_sum_single (refEnvRegs L k κ) hab]
  exact isSuppLE_smul _ (isSuppLE_sum _ fun _ _ => isSuppLE_sum _ fun _ _ =>
    isSuppLE_mul (isSuppLE_op1 (a := a) t ha _) (isSuppLE_op1 (a := b) t hb _))

private theorem isSuppLE_ptAt {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {a : TC.Addr L} (ha : addrLE t a)
    {M : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))} (hM : IsSuppLE t M) :
    IsSuppLE t ((refEnvRegs L k κ).ptAt a M) := by
  rw [TC.Regs.ptAt_apply]
  have hQ : IsSuppLE t (1 - (refEnvRegs L k κ).op1 a 1) :=
    isSuppLE_sub (isSuppLE_one t) (isSuppLE_op1 t ha 1)
  exact isSuppLE_add
    (isSuppLE_sum _ fun _ _ => isSuppLE_sum _ fun _ _ =>
      isSuppLE_mul (isSuppLE_mul (isSuppLE_op1 t ha _) hM) (isSuppLE_op1 t ha _))
    (isSuppLE_mul (isSuppLE_mul hQ hM) hQ)

private theorem isSuppLE_avAt {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (t : Fin L)
    {a : TC.Addr L} (ha : addrLE t a)
    {M : CMatrix (LC.Ref k × TC.Env L (LC.Lab1 k κ ⊕ LC.Lab1 k κ))} (hM : IsSuppLE t M) :
    IsSuppLE t ((refEnvRegs L k κ).avAt a M) := by
  rw [TC.Regs.avAt_apply]
  have hQ : IsSuppLE t (1 - (refEnvRegs L k κ).op1 a 1) :=
    isSuppLE_sub (isSuppLE_one t) (isSuppLE_op1 t ha 1)
  exact isSuppLE_add
    (isSuppLE_smul _ (isSuppLE_sum _ fun _ _ => isSuppLE_sum _ fun _ _ =>
      isSuppLE_mul (isSuppLE_mul (isSuppLE_op1 t ha _) hM) (isSuppLE_op1 t ha _)))
    (isSuppLE_mul (isSuppLE_mul hQ hM) hQ)

end LAppWeightsDefAux

section Layouts

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `TagProjData` for `psiRegs` on `PsiCfg P k κ`. -/
def psiTagProjData (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    TagProjData (psiRegs P k κ) where
  tagP := tagPProj P k κ
  tagC := tagCProj P k κ
  tagP_isHermitian := tagPProj_isHermitian P
  tagC_isHermitian := tagCProj_isHermitian P
  tagP_mul_self := tagPProj_mul_self P
  tagC_mul_self := tagCProj_mul_self P
  tagP_commute_tagP s t := by
    change tagPProj P k κ s * tagPProj P k κ t = tagPProj P k κ t * tagPProj P k κ s
    simp only [tagPProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext ω; exact mul_comm _ _
  tagC_commute_tagC s t := by
    change tagCProj P k κ s * tagCProj P k κ t = tagCProj P k κ t * tagCProj P k κ s
    simp only [tagCProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext ω; exact mul_comm _ _
  tagP_commute_tagC := tagPProj_commute_tagCProj P
  tagP_commute_op1 := tagPProj_commute_op1 P
  tagC_commute_op1 := tagCProj_commute_op1 P
  tagP_mul_slotIn_one := tagPProj_mul_op1_slotIn_one P
  tagP_mul_slotOut_one := tagPProj_mul_op1_slotOut_one P
  tagC_mul_slotIn_one := tagCProj_mul_op1_slotIn_one P
  tagC_mul_slotOut_one := tagCProj_mul_op1_slotOut_one P

/-- `TagProjData` for `refEnvRegs` on `LC.Ref k × LowEnv P k κ`. -/
def refEnvTagProjData (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    TagProjData (refEnvRegs P.L k κ) where
  tagP := tagPProjEnv P k κ
  tagC := tagCProjEnv P k κ
  tagP_isHermitian := tagPProjEnv_isHermitian P
  tagC_isHermitian := tagCProjEnv_isHermitian P
  tagP_mul_self := tagPProjEnv_mul_self P
  tagC_mul_self := tagCProjEnv_mul_self P
  tagP_commute_tagP s t := by
    change tagPProjEnv P k κ s * tagPProjEnv P k κ t = tagPProjEnv P k κ t * tagPProjEnv P k κ s
    simp only [tagPProjEnv, Matrix.diagonal_mul_diagonal]
    congr 1; funext q; exact mul_comm _ _
  tagC_commute_tagC s t := by
    change tagCProjEnv P k κ s * tagCProjEnv P k κ t = tagCProjEnv P k κ t * tagCProjEnv P k κ s
    simp only [tagCProjEnv, Matrix.diagonal_mul_diagonal]
    congr 1; funext q; exact mul_comm _ _
  tagP_commute_tagC s t := by
    change tagPProjEnv P k κ s * tagCProjEnv P k κ t = tagCProjEnv P k κ t * tagPProjEnv P k κ s
    simp only [tagPProjEnv, tagCProjEnv, Matrix.diagonal_mul_diagonal]
    congr 1; funext q; exact mul_comm _ _
  tagP_commute_op1 := tagPProjEnv_commute_op1 P
  tagC_commute_op1 := tagCProjEnv_commute_op1 P
  tagP_mul_slotIn_one s :=
    LAppWeightsDefAux.diag_mul_op_one_of_isSome ((refEnvRegs P.L k κ).lawful (Ireg s))
      (fun q => isSlotTagP P s (q.2 s)) fun q hP => by
        obtain ⟨j, v, hjv⟩ := (isSlotTagP_eq_true_iff P s _).mp hP
        change ((q.2 s).bind (TC.HasData.inField (k := k)).get).isSome = true
        rw [hjv]
        cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
  tagP_mul_slotOut_one := tagPProjEnv_mul_op1_slotOut_one P
  tagC_mul_slotIn_one s :=
    LAppWeightsDefAux.diag_mul_op_one_of_isSome ((refEnvRegs P.L k κ).lawful (Ireg s))
      (fun q => isSlotTagC P s (q.2 s)) fun q hC => by
        obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
        change ((q.2 s).bind (TC.HasData.inField (k := k)).get).isSome = true
        rw [hua]
        cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
  tagC_mul_slotOut_one := tagCProjEnv_mul_op1_slotOut_one P

/-- The `I_s` field on `MidCfg`, sitting at the first coordinate `ω'.1.1`. -/
def midOutLens (k : ℕ) : TC.Lens (TC.Dat k × Fin 2 × P.Junk) (TC.Dat k) :=
  (TC.Lens.whole (V := TC.Dat k)).fst

theorem midOutLens_lawful (k : ℕ) : (midOutLens P k).Lawful :=
  TC.Lens.Lawful.whole.fst

/-- Register layout on `MidCfg P k κ`: `.out` holds `I_s`, `.ref` holds `R`, and slot registers
read from `env`. -/
def midRegs (k : ℕ) (κ : Type) : TC.Regs (MidCfg P k κ) P.L k :=
  TC.Regs.cfg (midOutLens P k) (refDataLens k) (midOutLens_lawful P k) (refDataLens_lawful k)

/-- `P`-tag projector at slot `s` on `MidCfg`. -/
def tagPProjMid (k : ℕ) (κ : Type) [DecidableEq κ] (s : Fin P.L) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ tagPProjEnv P k κ s

/-- `C`-tag projector at slot `s` on `MidCfg`. -/
def tagCProjMid (k : ℕ) (κ : Type) [DecidableEq κ] (s : Fin P.L) : CMatrix (MidCfg P k κ) :=
  (1 : CMatrix (TC.Dat k × Fin 2 × P.Junk)) ⊗ₖ tagCProjEnv P k κ s

/-- `TagProjData` for `midRegs` on `MidCfg P k κ`. -/
def midTagProjData (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    TagProjData (midRegs P k κ) where
  tagP := tagPProjMid P k κ
  tagC := tagCProjMid P k κ
  tagP_isHermitian s := by
    rw [tagPProjMid, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (tagPProjEnv_isHermitian P s).eq]
  tagC_isHermitian s := by
    rw [tagCProjMid, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (tagCProjEnv_isHermitian P s).eq]
  tagP_mul_self s := by
    simp only [tagPProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one, tagPProjEnv_mul_self]
  tagC_mul_self s := by
    simp only [tagCProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one, tagCProjEnv_mul_self]
  tagP_commute_tagP s t := by
    change tagPProjMid P k κ s * tagPProjMid P k κ t = tagPProjMid P k κ t * tagPProjMid P k κ s
    simp only [tagPProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagP_commute_tagP s t).eq
  tagC_commute_tagC s t := by
    change tagCProjMid P k κ s * tagCProjMid P k κ t = tagCProjMid P k κ t * tagCProjMid P k κ s
    simp only [tagCProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagC_commute_tagC s t).eq
  tagP_commute_tagC s t := by
    change tagPProjMid P k κ s * tagCProjMid P k κ t = tagCProjMid P k κ t * tagPProjMid P k κ s
    simp only [tagPProjMid, tagCProjMid, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagP_commute_tagC s t).eq
  tagP_commute_op1 s a A := by
    by_cases ha : a = .out
    · subst ha
      change tagPProjMid P k κ s * (midRegs P k κ).op1 .out A =
        (midRegs P k κ).op1 .out A * tagPProjMid P k κ s
      rw [tagPProjMid, midRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · change tagPProjMid P k κ s * (midRegs P k κ).op1 a A =
        (midRegs P k κ).op1 a A * tagPProjMid P k κ s
      rw [tagPProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      exact (tagPProjEnv_commute_op1 P s a A).eq
  tagC_commute_op1 s a A := by
    by_cases ha : a = .out
    · subst ha
      change tagCProjMid P k κ s * (midRegs P k κ).op1 .out A =
        (midRegs P k κ).op1 .out A * tagCProjMid P k κ s
      rw [tagCProjMid, midRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · change tagCProjMid P k κ s * (midRegs P k κ).op1 a A =
        (midRegs P k κ).op1 a A * tagCProjMid P k κ s
      rw [tagCProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      exact (tagCProjEnv_commute_op1 P s a A).eq
  tagP_mul_slotIn_one s := by
    rw [tagPProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagP_mul_slotIn_one s
  tagP_mul_slotOut_one s := by
    rw [tagPProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagP_mul_slotOut_one s
  tagC_mul_slotIn_one s := by
    rw [tagCProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagC_mul_slotIn_one s
  tagC_mul_slotOut_one s := by
    rw [tagCProjMid, midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagC_mul_slotOut_one s

theorem midRegs_op1_ref_mul_out (M_R M_I : CMatrix (TC.Dat k)) :
    (midRegs P k κ).op1 .ref M_R * (midRegs P k κ).op1 .out M_I = midCenterOp P k κ M_R M_I := by
  rw [midRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
    TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change (midOutLens P k).op M_I ⊗ₖ (refEnvRegs P.L k κ).op1 .ref M_R = midCenterOp P k κ M_R M_I
  rw [show (refEnvRegs P.L k κ).op1 .ref M_R =
      (refDataLens k).op M_R ⊗ₖ (1 : CMatrix (LowEnv P k κ)) from
        TC.Regs.refEnv_op1_ref _ _ M_R]
  ext ⟨⟨i₁, h₁, z₁⟩, ⟨c₁, r₁, h₁'⟩, e₁⟩ ⟨⟨i₂, h₂, z₂⟩, ⟨c₂, r₂, h₂'⟩, e₂⟩
  have h1 : (midOutLens P k).op M_I (i₁, h₁, z₁) (i₂, h₂, z₂) =
      if h₁ = h₂ ∧ z₁ = z₂ then M_I i₁ i₂ else 0 := by
    rw [TC.Lens.op_apply]
    simp only [midOutLens, TC.Lens.fst, TC.Lens.whole, TC.Lens.link, Option.bind_some]
    by_cases hh : h₁ = h₂ <;> by_cases hz : z₁ = z₂ <;> simp [hh, hz]
  have h2 : (refDataLens k).op M_R (c₁, r₁, h₁') (c₂, r₂, h₂') =
      if c₁ = c₂ ∧ h₁' = h₂' then M_R r₁ r₂ else 0 := by
    rw [TC.Lens.op_apply]
    simp only [TC.Lens.link, refDataLens_get, refDataLens_set, Option.bind_some]
    by_cases hc : c₁ = c₂ <;> by_cases hh' : h₁' = h₂' <;> simp [hc, hh']
  simp only [Matrix.kroneckerMap_apply, h1, h2, Matrix.one_apply, midCenterOp, Matrix.of_apply]
  by_cases hh : h₁ = h₂ <;> by_cases hz : z₁ = z₂ <;> by_cases hc : c₁ = c₂ <;>
    by_cases hh' : h₁' = h₂' <;> by_cases he : e₁ = e₂ <;>
    simp [hh, hz, hc, hh', he, mul_comm]

/-- Configuration space `(TC.Dat k) × (LC.Ref k × LowEnv P k κ)` carrying the auxiliary `Y`
register of `[L23]` (`weights.tex` line 249) at address `.out`. -/
abbrev RefEnvYCfg (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (k : ℕ) (κ : Type) : Type :=
  TC.Cfg (TC.Dat k) (LC.Ref k) P.L (LC.Lab1 k κ ⊕ LC.Lab1 k κ)

instance instDecidableEqRefEnvYCfg (k : ℕ) (κ : Type) [DecidableEq κ] :
    DecidableEq (RefEnvYCfg P k κ) :=
  @instDecidableEqProd _ _ inferInstance (instDecidableEqRefLowEnv P.L k κ)

/-- Register layout on `RefEnvYCfg P k κ`: `.out` holds the auxiliary `Y`, `.ref` holds `R`, and
slot registers read from `env`. -/
def refEnvYRegs (k : ℕ) (κ : Type) : TC.Regs (RefEnvYCfg P k κ) P.L k :=
  TC.Regs.cfg (TC.Lens.whole (V := TC.Dat k)) (refDataLens k) TC.Lens.Lawful.whole
    (refDataLens_lawful k)

/-- `P`-tag projector on `RefEnvYCfg`. -/
def tagPProjRefEnvY (k : ℕ) (κ : Type) [DecidableEq κ] (s : Fin P.L) :
    CMatrix (RefEnvYCfg P k κ) :=
  (1 : CMatrix (TC.Dat k)) ⊗ₖ tagPProjEnv P k κ s

/-- `C`-tag projector on `RefEnvYCfg`. -/
def tagCProjRefEnvY (k : ℕ) (κ : Type) [DecidableEq κ] (s : Fin P.L) :
    CMatrix (RefEnvYCfg P k κ) :=
  (1 : CMatrix (TC.Dat k)) ⊗ₖ tagCProjEnv P k κ s

/-- `TagProjData` for `refEnvYRegs` on `RefEnvYCfg P k κ`. -/
def refEnvYTagProjData (k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    TagProjData (refEnvYRegs P k κ) where
  tagP := tagPProjRefEnvY P k κ
  tagC := tagCProjRefEnvY P k κ
  tagP_isHermitian s := by
    rw [tagPProjRefEnvY, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (tagPProjEnv_isHermitian P s).eq]
  tagC_isHermitian s := by
    rw [tagCProjRefEnvY, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (tagCProjEnv_isHermitian P s).eq]
  tagP_mul_self s := by
    simp only [tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one, tagPProjEnv_mul_self]
  tagC_mul_self s := by
    simp only [tagCProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one, tagCProjEnv_mul_self]
  tagP_commute_tagP s t := by
    change tagPProjRefEnvY P k κ s * tagPProjRefEnvY P k κ t =
      tagPProjRefEnvY P k κ t * tagPProjRefEnvY P k κ s
    simp only [tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagP_commute_tagP s t).eq
  tagC_commute_tagC s t := by
    change tagCProjRefEnvY P k κ s * tagCProjRefEnvY P k κ t =
      tagCProjRefEnvY P k κ t * tagCProjRefEnvY P k κ s
    simp only [tagCProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagC_commute_tagC s t).eq
  tagP_commute_tagC s t := by
    change tagPProjRefEnvY P k κ s * tagCProjRefEnvY P k κ t =
      tagCProjRefEnvY P k κ t * tagPProjRefEnvY P k κ s
    simp only [tagPProjRefEnvY, tagCProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    exact ((refEnvTagProjData P k κ).tagP_commute_tagC s t).eq
  tagP_commute_op1 s a A := by
    by_cases ha : a = .out
    · subst ha
      change tagPProjRefEnvY P k κ s * (refEnvYRegs P k κ).op1 .out A =
        (refEnvYRegs P k κ).op1 .out A * tagPProjRefEnvY P k κ s
      rw [tagPProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · change tagPProjRefEnvY P k κ s * (refEnvYRegs P k κ).op1 a A =
        (refEnvYRegs P k κ).op1 a A * tagPProjRefEnvY P k κ s
      rw [tagPProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      exact (tagPProjEnv_commute_op1 P s a A).eq
  tagC_commute_op1 s a A := by
    by_cases ha : a = .out
    · subst ha
      change tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).op1 .out A =
        (refEnvYRegs P k κ).op1 .out A * tagCProjRefEnvY P k κ s
      rw [tagCProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_out, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    · change tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).op1 a A =
        (refEnvYRegs P k κ).op1 a A * tagCProjRefEnvY P k κ s
      rw [tagCProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      exact (tagCProjEnv_commute_op1 P s a A).eq
  tagP_mul_slotIn_one s := by
    rw [tagPProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagP_mul_slotIn_one s
  tagP_mul_slotOut_one s := by
    rw [tagPProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagP_mul_slotOut_one s
  tagC_mul_slotIn_one s := by
    rw [tagCProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagC_mul_slotIn_one s
  tagC_mul_slotOut_one s := by
    rw [tagCProjRefEnvY, refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    exact (refEnvTagProjData P k κ).tagC_mul_slotOut_one s

omit [Fintype κ] in
theorem refEnvYRegs_op1_out_one : (refEnvYRegs P k κ).op1 .out 1 = 1 := by
  rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole, one_kronecker_one]

end Layouts

/-! ### Def B.4 weights on `PsiCfg` (plan names: `Kt`, `Bt`, `Rs`, `Est`, ...) -/

section PsiWeights

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **Def B.4 (`Q_s`)**: `Q_s = Π^C_s Φ_{F O_s}` on `PsiCfg`. -/
def Qs (s : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  tagCProj P k κ s * (psiRegs P k κ).bellAt .out (Oreg s)

variable (k κ) in
/-- **Def B.4 (`L_t`)**: `L_t = Π^P_t Φ_{R I_t}` on `PsiCfg`. -/
def Lt (t : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightL (psiRegs P k κ) (tagPProj P k κ) t

variable (k κ) in
/-- **Plan `Kt`** (Def B.4): `K_t = (1 + θ ∑_{j ∈ slotSet P π, j < t} L_j)⁻¹` on `PsiCfg`. -/
def Kt (π : Bool) (θ : ℝ) (t : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightK (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ t

variable (k κ) in
/-- **Plan `Bt`** (Def B.4): `B_t = D_Rᴴ K_t L_t K_t D_R` on `PsiCfg`. -/
def Bt (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightB (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ D₀ t

variable (k κ) in
/-- **Plan `Rs`** (Def B.4):
`R_s = [(1 + λ ∑_{i ∈ slotSet P (!π), i < s} Π^C_i Φ_{I_s I_i})⁻¹]^{T_{I_s}}` on `PsiCfg`. -/
def Rs (π : Bool) (lam : ℝ) (s : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightRAt (psiRegs P k κ) (tagCProj P k κ) (slotSet P (!π)) (Ireg s) s lam

variable (k κ) in
/-- **Def B.4 (`P_{st}`)**: `P_{st} = Π^C_s Π^P_t Φ_{I_s O_t}` on `PsiCfg`. -/
def Pst (s t : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightPAt (psiRegs P k κ) (tagCProj P k κ) (Ireg s) (Oreg t) (tagPProj P k κ t) s

variable (k κ) in
/-- **Plan `Est`** (Def B.4): `E_{st} = E_{O_t}ᴴ R_s P_{st} R_s E_{O_t}` on `PsiCfg`. -/
def Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) : CMatrix (PsiCfg P k κ) :=
  weightEAt (psiRegs P k κ) (tagCProj P k κ) (slotSet P (!π)) (Ireg s) (Oreg t)
    (tagPProj P k κ t) s lam E₀

theorem Qs_isHermitian (s : Fin P.L) : (Qs P k κ s).IsHermitian := by
  have hc := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s)
    (a := .out) (b := Oreg s) (by intro h; cases h)
  rw [Qs, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    ((psiRegs P k κ).bellAt_isHermitian (by intro h; cases h)).eq, (tagCProj_isHermitian P s).eq,
    hc.eq]

theorem Qs_mul_self (s : Fin P.L) : Qs P k κ s * Qs P k κ s = Qs P k κ s := by
  have hc := commute_bellAt_of_commute_op1 (psiRegs P k κ) (tagCProj_commute_op1 P s)
    (a := .out) (b := Oreg s) (by intro h; cases h)
  calc Qs P k κ s * Qs P k κ s
      = (tagCProj P k κ s * tagCProj P k κ s) *
          ((psiRegs P k κ).bellAt .out (Oreg s) * (psiRegs P k κ).bellAt .out (Oreg s)) := by
        simp only [Qs, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((psiRegs P k κ).bellAt _ _), hc.symm.eq, Matrix.mul_assoc]
    _ = Qs P k κ s := by
        rw [tagCProj_mul_self, (psiRegs P k κ).bellAt_mul_self (by intro h; cases h), Qs]

theorem Qs_posSemidef (s : Fin P.L) : (Qs P k κ s).PosSemidef :=
  TC.posSemidef_of_isProj (Qs_isHermitian P s) (Qs_mul_self P s)

theorem Qs_le_one (s : Fin P.L) : Qs P k κ s ≤ 1 :=
  TC.isProj_le_one (Qs_isHermitian P s) (Qs_mul_self P s)

theorem Kt_posDef (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    (Kt P k κ π θ t).PosDef :=
  weightK_posDef _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P) (tagPProj_commute_op1 P) hθ t

theorem Kt_le_one (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    Kt P k κ π θ t ≤ 1 :=
  weightK_le_one _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P) (tagPProj_commute_op1 P) hθ t

theorem norm_Kt_le (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    ‖Kt P k κ π θ t‖ ≤ 1 :=
  norm_weightK_le _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P) (tagPProj_commute_op1 P) hθ t

theorem Bt_posSemidef (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    (Bt P k κ π θ D₀ t).PosSemidef :=
  weightB_posSemidef _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ D₀ t

/-- **Plan `Bt_le_one`**: `B_t ⪯ 1` for `0 ≤ θ` and `‖D₀‖ ≤ 1`. -/
theorem Bt_le_one (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1)
    (t : Fin P.L) : Bt P k κ π θ D₀ t ≤ 1 :=
  weightB_le_one _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ hD t

theorem norm_Bt_le (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1)
    (t : Fin P.L) : ‖Bt P k κ π θ D₀ t‖ ≤ 1 :=
  norm_weightB_le _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ hD t

theorem sum_Kt_Lt_Kt_le (π : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∑ t ∈ slotSet P π, Kt P k κ π θ t * Lt P k κ t * Kt P k κ π θ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  sum_weightK_weightL_weightK_le _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ

/-- **Plan `sum_Bt_le`**: `∑_{t ∈ slotSet P π} B_t ⪯ ((1 + θ) / θ) • 1`. -/
theorem sum_Bt_le (π : Bool) {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, Bt P k κ π θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  sum_weightB_le _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ hD

/-- Low-range form of `sum_Bt_le`: `∑_t B_t ⪯ (2 / λ · y) • 1` for `θ = outTheta LP π`. -/
theorem sum_Bt_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (π : Bool)
    {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, Bt P k (TC.Dat k) π (outTheta LP π) D₀ t ≤
      ((2 / cs.lam * outLen LP π : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k (TC.Dat k))) := by
  refine (sum_Bt_le P π (outTheta_pos LP π) hD).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr (one_add_outTheta_div_le LP π)))

theorem sum_Bt_sq_le (π : Bool) {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, Bt P k κ π θ D₀ t * Bt P k κ π θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  sum_weightB_sq_le _ _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
    (tagPProj_commute_op1 P) hθ hD

/-- `[X3]` on `PsiCfg`: `L_t (1 - K_t)² L_t ⪯ (θ |{j ∈ slotSet P π | j < t}| / N) L_t`. -/
theorem Lt_mul_one_sub_Kt_sq_mul_Lt_le (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) :
    Lt P k κ t * (1 - Kt P k κ π θ t) ^ 2 * Lt P k κ t ≤
      ((θ * (((slotSet P π).filter (· < t)).card : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • Lt P k κ t :=
  weightL_mul_one_sub_weightK_sq_mul_weightL_le _ _ (psiTagProjData P k κ) hθ t

theorem Rs_bounds (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    0 ≤ Rs P k κ π lam s ∧
      Rs P k κ π lam s ≤ ((1 + lam : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  weightRAt_bounds _ _ (psiTagProjData P k κ) (Ireg s) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam

theorem Rs_isHermitian (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    (Rs P k κ π lam s).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (Rs_bounds P π hlam s).1).isHermitian

theorem norm_Rs_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    ‖Rs P k κ π lam s‖ ≤ 1 + lam :=
  norm_weightRAt_le _ _ (psiTagProjData P k κ) (Ireg s) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam

theorem Est_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) : (Est P k κ π lam E₀ s t).PosSemidef :=
  weightEAt_posSemidef _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam E₀

theorem Est_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (s t : Fin P.L) :
    Est P k κ π lam E₀ s t ≤ (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  weightEAt_le _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam hE

theorem norm_Est_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (s t : Fin P.L) : ‖Est P k κ π lam E₀ s t‖ ≤ (1 + lam) ^ 2 :=
  norm_weightEAt_le _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam hE

/-- **Plan `sum_Est_le`**: `∑_{s ∈ slotSet P (!π), s < t} E_{st} ⪯ ((1 + λ) / λ) • 1`. -/
theorem sum_Est_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (t : Fin P.L) :
    ∑ s ∈ (slotSet P (!π)).filter (· < t), Est P k κ π lam E₀ s t ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  sum_weightEAt_le _ _ (psiTagProjData P k κ) (fun i _ => (Ireg_ne_Oreg i t).symm)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) hlam hE t

/-- Low-range form of `sum_Est_le`: `∑_{s < t} E_{st} ⪯ (2 / λ) • 1` for `0 < λ ≤ 1`. -/
theorem sum_Est_le_low (π : Bool) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (t : Fin P.L) :
    ∑ s ∈ (slotSet P (!π)).filter (· < t), Est P k κ π lam E₀ s t ≤
      ((2 / lam : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) := by
  refine (sum_Est_le P π hl0 hE t).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr (one_add_lam_div_le hl0 hl1)))

/-- **Plan `avOut_Est`** (exact, with tag projectors):
`av_{O_t} E_{st} = N⁻¹ • (Π^C_s Π^P_t R_s ((E₀ E₀ᴴ)ᵀ)_{I_s} R_s)`. -/
theorem avOut_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) =
      (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * tagPProj P k κ t * Rs P k κ π lam s *
        (psiRegs P k κ).op1 (Ireg s) (E₀ * E₀ᴴ)ᵀ * Rs P k κ π lam s) :=
  avOut_weightEAt _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t)
    (tagPProj_mul_op1_slotOut_one P t) s
    (fun i _ => (Ireg_ne_Oreg i t).symm) lam E₀

theorem avOut_Est_le_sq (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s t : Fin P.L) :
    (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) ≤
      (4 ^ k : ℂ)⁻¹ • (tagCProj P k κ s * tagPProj P k κ t * Rs P k κ π lam s *
        Rs P k κ π lam s) :=
  avOut_weightEAt_le_sq _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t)
    (tagPProj_mul_op1_slotOut_one P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)
    (fun i _ => (Ireg_ne_Oreg i t).symm) hlam hE

theorem avOut_Est_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s t : Fin P.L) :
    (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) ≤
      (((1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  avOut_weightEAt_le _ _ (psiTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t)
    (tagPProj_mul_op1_slotOut_one P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)
    (fun i _ => (Ireg_ne_Oreg i t).symm) hlam hE

theorem sum_avOut_Est_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (t : Fin P.L) :
    ∑ s ∈ (slotSet P (!π)).filter (· < t),
        (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (PsiCfg P k κ)) :=
  sum_avOut_weightEAt_le _ _ (psiTagProjData P k κ) (fun i _ => (Ireg_ne_Oreg i t).symm)
    (tagPProj_isHermitian P t) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) hlam hE t

theorem tagCProj_mul_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    tagCProj P k κ s * Est P k κ π lam E₀ s t = Est P k κ π lam E₀ s t :=
  tagC_mul_weightEAt _ _ (psiTagProjData P k κ) (fun i => tagPProj_commute_tagCProj P t i) s lam E₀

theorem tagPProj_mul_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    tagPProj P k κ t * Est P k κ π lam E₀ s t = Est P k κ π lam E₀ s t :=
  pTag_mul_weightEAt _ _ (psiTagProjData P k κ) (tagPProj_mul_self P t)
    (fun i => tagPProj_commute_tagCProj P t i) (tagPProj_commute_op1 P t) s lam E₀

theorem tagPProj_mul_Bt (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    tagPProj P k κ t * Bt P k κ π θ D₀ t = Bt P k κ π θ D₀ t :=
  tagP_mul_weightB _ _ (psiTagProjData P k κ) θ D₀ t

theorem Qs_commute_Bt (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Commute (Qs P k κ s) (Bt P k κ π θ D₀ t) :=
  LAppWeightsDefAux.weightB_commute_of_commute (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ D₀ t
    (fun j => (tagPProj_commute_tagCProj P j s).symm.mul_left
      (tagPProj_commute_op2 P j (by intro h; cases h) _).symm)
    (fun A => (tagCProj_commute_op1 P s .ref A).mul_left
      ((psiRegs P k κ).op1_op2_commute (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) A _).symm)
    (fun j _ => (tagCProj_commute_op2 P s (by intro h; cases h) _).mul_left
      ((psiRegs P k κ).op2_commute_of_disjoint (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        _ _))

theorem Qs_commute_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) : Commute (Qs P k κ s) (Est P k κ π lam E₀ s t) := by
  by_cases hst : s = t
  · subst hst
    have h0 : Est P k κ π lam E₀ s s = 0 :=
      LAppWeightsDefAux.weightEAt_eq_zero_of_tagP_mul_tagC (psiRegs P k κ) (psiTagProjData P k κ)
        (slotSet P (!π)) (Ireg s) (Oreg s) s lam E₀ (tagPProj_mul_tagCProj P s)
    rw [h0]; exact Commute.zero_right _
  · have hOsOt : Oreg s ≠ Oreg t := fun h => hst (Oreg_injective h)
    have hcQ_C : ∀ i, Commute (Qs P k κ s) (tagCProj P k κ i) := fun i =>
      ((psiTagProjData P k κ).tagC_commute_tagC s i).mul_left
        (tagCProj_commute_op2 P i (by intro h; cases h) _).symm
    have hcQ_P : Commute (Qs P k κ s) (tagPProj P k κ t) :=
      (tagPProj_commute_tagCProj P t s).symm.mul_left
        (tagPProj_commute_op2 P t (by intro h; cases h) _).symm
    have hcQ_Ot : ∀ A, Commute (Qs P k κ s) ((psiRegs P k κ).op1 (Oreg t) A) := fun A =>
      (tagCProj_commute_op1 P s (Oreg t) A).mul_left
        ((psiRegs P k κ).op1_op2_commute (by intro h; cases h) (by intro h; cases h)
          hOsOt.symm A _).symm
    have hcQ_Is : ∀ A, Commute (Qs P k κ s) ((psiRegs P k κ).op1 (Ireg s) A) := fun A =>
      (tagCProj_commute_op1 P s (Ireg s) A).mul_left
        ((psiRegs P k κ).op1_op2_commute (by intro h; cases h) (by intro h; cases h)
          (Ireg_ne_Oreg s s) A _).symm
    have hcQ_R : Commute (Qs P k κ s) (Rs P k κ π lam s) :=
      LAppWeightsDefAux.weightRAt_commute_of_parts (psiRegs P k κ) (tagCProj P k κ)
        (slotSet P (!π)) (Ireg s) s lam (fun i _ => hcQ_C i) hcQ_Is
        (fun i hi => (tagCProj_commute_op2 P s
            (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2) (TC.Addr.slotIn.inj h).symm) _).mul_left
          ((psiRegs P k κ).op2_commute_of_disjoint (by intro h; cases h)
            (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2) (TC.Addr.slotIn.inj h).symm)
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            _ _))
    have hcQ_bell : Commute (Qs P k κ s) ((psiRegs P k κ).bellAt (Ireg s) (Oreg t)) :=
      (tagCProj_commute_op2 P s (by intro h; cases h) _).mul_left
        ((psiRegs P k κ).op2_commute_of_disjoint (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hOsOt _ _)
    have hcQ_E : Commute (Qs P k κ s) ((psiRegs P k κ).op1 (Oreg t) E₀)ᴴ := by
      rw [(psiRegs P k κ).op1_conjTranspose]; exact hcQ_Ot E₀ᴴ
    exact ((((hcQ_E.mul_right hcQ_R).mul_right
      (((hcQ_C s).mul_right hcQ_P).mul_right hcQ_bell)).mul_right hcQ_R).mul_right (hcQ_Ot E₀))

theorem Qs_commute_avOut_Est (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) :
    Commute (Qs P k κ s) ((psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
  by_cases hst : s = t
  · subst hst
    have h0 : Est P k κ π lam E₀ s s = 0 :=
      LAppWeightsDefAux.weightEAt_eq_zero_of_tagP_mul_tagC (psiRegs P k κ) (psiTagProjData P k κ)
        (slotSet P (!π)) (Ireg s) (Oreg s) s lam E₀ (tagPProj_mul_tagCProj P s)
    rw [h0, map_zero]; exact Commute.zero_right _
  · have hOsOt : Oreg s ≠ Oreg t := fun h => hst (Oreg_injective h)
    have hM : ∀ A, Commute (Qs P k κ s) ((psiRegs P k κ).op1 (Oreg t) A) := fun A =>
      (tagCProj_commute_op1 P s (Oreg t) A).mul_left
        ((psiRegs P k κ).op1_op2_commute (by intro h; cases h) (by intro h; cases h)
          hOsOt.symm A _).symm
    have hE : Commute (Qs P k κ s) (Est P k κ π lam E₀ s t) :=
      Qs_commute_Est P π lam E₀ hs
    change Qs P k κ s * (psiRegs P k κ).avAt (Oreg t) _ =
      (psiRegs P k κ).avAt (Oreg t) _ * Qs P k κ s
    rw [← (psiRegs P k κ).avAt_mul_left hM, ← (psiRegs P k κ).avAt_mul_right hM, hE.eq]

namespace LAppWeightsDefAux

private theorem weightL_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagP : Fin L → CMatrix (R × TC.Env L Lab)) (t : Fin L) :
    weightL (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun j => (1 : CMatrix X) ⊗ₖ tagP j) t =
      (1 : CMatrix X) ⊗ₖ weightL (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagP t := by
  rw [weightL, weightL, cfg_bellAt_of_ne_out oL rL hoL hrL (by intro h; cases h) (by intro h; cases h),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem weightK_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagP : Fin L → CMatrix (R × TC.Env L Lab))
    (outSlots : Finset (Fin L)) (θ : ℝ) (t : Fin L) :
    weightK (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun j => (1 : CMatrix X) ⊗ₖ tagP j)
        outSlots θ t =
      (1 : CMatrix X) ⊗ₖ weightK (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagP outSlots θ t := by
  simp only [weightK]
  have hsum : ∑ j ∈ outSlots.filter (· < t),
        weightL (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun i => (1 : CMatrix X) ⊗ₖ tagP i) j =
      (1 : CMatrix X) ⊗ₖ ∑ j ∈ outSlots.filter (· < t),
        weightL (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagP j := by
    rw [kronecker_sum_right]
    exact Finset.sum_congr rfl fun j _ => weightL_cfg_eq_one_kron oL rL hoL hrL tagP j
  rw [hsum, ← Matrix.kronecker_smul, ← Matrix.one_kronecker_one, ← Matrix.kronecker_add,
    one_kronecker_inv]

private theorem weightB_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagP : Fin L → CMatrix (R × TC.Env L Lab))
    (outSlots : Finset (Fin L)) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin L) :
    weightB (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun j => (1 : CMatrix X) ⊗ₖ tagP j)
        outSlots θ D₀ t =
      (1 : CMatrix X) ⊗ₖ
        weightB (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagP outSlots θ D₀ t := by
  simp only [weightB,
    TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL (a := .ref) (by intro h; cases h) D₀,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    weightK_cfg_eq_one_kron oL rL hoL hrL tagP outSlots θ t,
    weightL_cfg_eq_one_kron oL rL hoL hrL tagP t]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem weightRAt_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagC : Fin L → CMatrix (R × TC.Env L Lab))
    (retSlots : Finset (Fin L)) {cAddr : TC.Addr L} (hc : cAddr ≠ .out) (s : Fin L) (lam : ℝ) :
    weightRAt (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun i => (1 : CMatrix X) ⊗ₖ tagC i)
        retSlots cAddr s lam =
      (1 : CMatrix X) ⊗ₖ
        weightRAt (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagC retSlots cAddr s lam := by
  simp only [weightRAt, bellResolventAt, retSumAt]
  have hsum : ∑ i ∈ retSlots.filter (· < s),
        ((1 : CMatrix X) ⊗ₖ tagC i) *
          (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)).bellAt cAddr (.slotIn i) =
      (1 : CMatrix X) ⊗ₖ ∑ i ∈ retSlots.filter (· < s),
        tagC i * (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt cAddr (.slotIn i) := by
    rw [kronecker_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cfg_bellAt_of_ne_out oL rL hoL hrL hc (by intro h; cases h),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hsum, ← Matrix.kronecker_smul, ← Matrix.one_kronecker_one, ← Matrix.kronecker_add,
    one_kronecker_inv]
  exact cfg_ptAt_one_kron oL rL hoL hrL hc _

private theorem weightPAt_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagC : Fin L → CMatrix (R × TC.Env L Lab))
    {cAddr outAddr : TC.Addr L} (hc : cAddr ≠ .out) (ho : outAddr ≠ .out)
    (pTag : CMatrix (R × TC.Env L Lab)) (s : Fin L) :
    weightPAt (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun i => (1 : CMatrix X) ⊗ₖ tagC i)
        cAddr outAddr ((1 : CMatrix X) ⊗ₖ pTag) s =
      (1 : CMatrix X) ⊗ₖ
        weightPAt (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagC cAddr outAddr pTag s := by
  simp only [weightPAt, cfg_bellAt_of_ne_out oL rL hoL hrL hc ho,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem weightEAt_cfg_eq_one_kron {X R Lab : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab] {L k : ℕ}
    [TC.HasData Lab k] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (tagC : Fin L → CMatrix (R × TC.Env L Lab))
    (retSlots : Finset (Fin L)) {cAddr outAddr : TC.Addr L} (hc : cAddr ≠ .out) (ho : outAddr ≠ .out)
    (pTag : CMatrix (R × TC.Env L Lab)) (s : Fin L) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) :
    weightEAt (TC.Regs.cfg oL rL hoL hrL (Lab := Lab)) (fun i => (1 : CMatrix X) ⊗ₖ tagC i)
        retSlots cAddr outAddr ((1 : CMatrix X) ⊗ₖ pTag) s lam E₀ =
      (1 : CMatrix X) ⊗ₖ
        weightEAt (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)) tagC retSlots cAddr outAddr
          pTag s lam E₀ := by
  simp only [weightEAt, TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL ho E₀,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    weightRAt_cfg_eq_one_kron oL rL hoL hrL tagC retSlots hc s lam,
    weightPAt_cfg_eq_one_kron oL rL hoL hrL tagC hc ho pTag s]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]

set_option maxHeartbeats 800000 in
private theorem weightEAt_commute_weightB_env {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) :
    Commute (weightB (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ D₀ t)
      (weightEAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π))
        (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀) := by
  let ℛ := refEnvRegs P.L k κ
  let hT := refEnvTagProjData P k κ
  have hPC0 : ∀ u : Fin P.L, tagPProjEnv P k κ u * tagCProjEnv P k κ u = 0 := by
    intro u; ext q₁ q₂
    by_cases h : q₁ = q₂
    · subst h; simp only [tagPProjEnv, tagCProjEnv, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.zero_apply]
      split_ifs with hP hC
      · exact absurd ⟨hP, hC⟩ (not_isSlotTagP_and_isSlotTagC P u _)
      · simp
      · simp
      · simp
    · simp [tagPProjEnv, tagCProjEnv, Matrix.diagonal_apply_ne _ h]
  by_cases hst : s = t
  · subst hst
    have h0' : hT.tagP s * hT.tagC s = 0 := hPC0 s
    have h0 : weightEAt ℛ (tagCProjEnv P k κ) (slotSet P (!π))
        (Ireg s) (Oreg s) (tagPProjEnv P k κ s) s lam E₀ = 0 :=
      weightEAt_eq_zero_of_tagP_mul_tagC ℛ hT (slotSet P (!π)) (Ireg s) (Oreg s) s lam E₀ h0'
    rw [h0]
    exact Commute.zero_right _
  · set S := (slotSet P (!π)).filter (· < s)
    set A := 1 + (lam : ℂ) • ∑ i ∈ S, tagCProjEnv P k κ i * ℛ.bellAt (Ireg s) (.slotIn i)
    set B := 1 + (lam : ℂ) • ∑ i ∈ S.erase t, tagCProjEnv P k κ i * ℛ.bellAt (Ireg s) (.slotIn i)
    by_cases hAdet : IsUnit A.det
    · have hBdet : IsUnit B.det :=
        isUnit_erase_of_isUnit_retSum_env (isSlotTagC P) (refDataLens k) (refDataLens_lawful k)
          (fun u => by cases hu : P.pattern u <;> simp [isSlotTagC, hu])
          (tagCProjEnv P k κ) (fun _ => rfl)
          (slotSet P (!π)) s t lam
          (by
            have hc : Commute (hT.tagC t) (ℛ.bellAt (Ireg s) (Ireg t)) :=
              commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 t)
                (fun h => hst (Ireg_injective h))
            exact hc) hAdet
      have hdisj : Disjoint (slotSet P (!π)) (slotSet P π) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (ne_of_mem_slotSet_ne (by cases π <;> decide) h1 h2) rfl
      set R := weightRAt ℛ (tagCProjEnv P k κ) (slotSet P (!π)) (Ireg s) s lam
      set R' := ℛ.ptAt (Ireg s) B⁻¹
      have hcP_A : Commute (tagPProjEnv P k κ t) A := by
        change Commute (hT.tagP t)
          (1 + (lam : ℂ) • ∑ i ∈ S, hT.tagC i * ℛ.bellAt (Ireg s) (Ireg i))
        exact (Commute.one_right _).add_right ((Commute.sum_right _ _ _ fun i hi =>
          (hT.tagP_commute_tagC t i).mul_right
            (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t)
              (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2)
                (Ireg_injective h).symm))).smul_right _)
      have hPAB : tagPProjEnv P k κ t * A = tagPProjEnv P k κ t * B := by
        by_cases htS : t ∈ S
        · simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
          congr 2
          rw [← Finset.add_sum_erase S _ htS, Matrix.mul_add, ← Matrix.mul_assoc, hPC0 t,
            Matrix.zero_mul, zero_add]
        · simp [A, B, Finset.erase_eq_of_notMem htS]
      have hPAinv : tagPProjEnv P k κ t * A⁻¹ = tagPProjEnv P k κ t * B⁻¹ := by
        set P0 := tagPProjEnv P k κ t
        have hPABinv : P0 * A⁻¹ * B = P0 * B * A⁻¹ :=
          calc P0 * A⁻¹ * B
              = A⁻¹ * (P0 * B) := by
                rw [← Matrix.mul_assoc, (commute_nonsing_inv hcP_A).eq, Matrix.mul_assoc]
            _ = A⁻¹ * (P0 * A) := by rw [← hPAB]
            _ = P0 * (A⁻¹ * A) := by
                rw [← Matrix.mul_assoc, (commute_nonsing_inv hcP_A).symm.eq, Matrix.mul_assoc]
            _ = P0 := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
            _ = (P0 * B) * A⁻¹ := by
                rw [← hPAB, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
        calc P0 * A⁻¹
            = P0 * A⁻¹ * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
          _ = (P0 * A⁻¹ * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (P0 * B) * A⁻¹ * B⁻¹ := by rw [hPABinv]
          _ = (P0 * A) * A⁻¹ * B⁻¹ := by rw [← hPAB]
          _ = P0 * B⁻¹ := by rw [Matrix.mul_assoc P0 A A⁻¹, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
      have hPR : tagPProjEnv P k κ t * R = tagPProjEnv P k κ t * R' := by
        have hpO : ∀ A, Commute (tagPProjEnv P k κ t) (ℛ.op1 (Ireg s) A) := hT.tagP_commute_op1 t (Ireg s)
        change tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) A⁻¹ = tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) B⁻¹
        rw [← ℛ.ptAt_mul_left hpO, ← ℛ.ptAt_mul_left hpO, hPAinv]
      set Bt0 := weightB ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
      have hBt_P : Commute Bt0 (tagPProjEnv P k κ t) :=
        (weightB_commute_tag ℛ (slotSet P π) hT (hT.tagP_commute_tagP t) (hT.tagP_commute_op1 t)
          θ D₀ t).symm
      have hBt_C : Commute Bt0 (tagCProjEnv P k κ s) :=
        (weightB_commute_tag ℛ (slotSet P π) hT (fun j => (hT.tagP_commute_tagC j s).symm)
          (hT.tagC_commute_op1 s) θ D₀ t).symm
      have hBt_Ot : ∀ M, Commute Bt0 (ℛ.op1 (Oreg t) M) := fun M =>
        (weightB_commute_of_commute ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
          (fun j => (hT.tagP_commute_op1 j (Oreg t) M).symm)
          (fun X => ℛ.op1_commute (by intro h; cases h) _ _)
          (fun j _ => ℛ.op1_op2_commute (a := .ref) (b := .slotIn j) (c := Oreg t)
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            M (LC.bellProj (TC.Dat k)))).symm
      have hBt_Is : ∀ M, Commute Bt0 (ℛ.op1 (Ireg s) M) := fun M =>
        (weightB_commute_of_commute ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
          (fun j => (hT.tagP_commute_op1 j (Ireg s) M).symm)
          (fun X => ℛ.op1_commute (by intro h; cases h) _ _)
          (fun j hj => ℛ.op1_op2_commute (a := .ref) (b := .slotIn j) (c := Ireg s)
            (by intro h; cases h) (by intro h; cases h)
            (by
              rcases hj with hj | rfl
              · exact fun h => Finset.disjoint_left.mp hdisj hs (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
              · exact fun h => hst (Ireg_injective h))
            M (LC.bellProj (TC.Dat k)))).symm
      have hBt_R' : Commute Bt0 R' := by
        have hK : Commute Bt0 B⁻¹ :=
          commute_nonsing_inv ((Commute.one_right _).add_right
            ((Commute.sum_right _ _ _ fun i hi => by
              have hiS := Finset.mem_of_mem_erase hi
              have hit : i ≠ t := (Finset.mem_erase.mp hi).1
              have hi_ret : i ∈ slotSet P (!π) := (Finset.mem_filter.mp hiS).1
              have hcC : Commute Bt0 (tagCProjEnv P k κ i) :=
                (weightB_commute_tag ℛ (slotSet P π) hT (fun j => (hT.tagP_commute_tagC j i).symm)
                  (hT.tagC_commute_op1 i) θ D₀ t).symm
              have hc_bell : Commute Bt0 (ℛ.bellAt (Ireg s) (.slotIn i)) :=
                (weightB_commute_of_commute ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
                  (fun j => (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j)
                    (fun h => (ne_of_lt (Finset.mem_filter.mp hiS).2) (Ireg_injective h).symm)).symm)
                  (fun M => (ℛ.op1_op2_commute (a := Ireg s) (b := .slotIn i) (c := .ref)
                    (fun h => (ne_of_lt (Finset.mem_filter.mp hiS).2) (Ireg_injective h).symm)
                    (by intro h; cases h) (by intro h; cases h) M (LC.bellProj (TC.Dat k))).symm)
                  (fun j hj => ℛ.op2_commute_of_disjoint
                    (a := Ireg s) (b := .slotIn i) (c := .ref) (e := .slotIn j)
                    (fun h => (ne_of_lt (Finset.mem_filter.mp hiS).2) (Ireg_injective h).symm)
                    (by intro h; cases h)
                    (by intro h; cases h)
                    (by rcases hj with hj | rfl
                        · exact fun h => Finset.disjoint_left.mp hdisj hs (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
                        · exact fun h => hst (Ireg_injective h))
                    (by intro h; cases h)
                    (by rcases hj with hj | rfl
                        · exact fun h => Finset.disjoint_left.mp hdisj hi_ret (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
                        · exact fun h => hit (Ireg_injective h))
                    _ _)).symm
              exact hcC.mul_right hc_bell).smul_right _))
        change Bt0 * ℛ.ptAt (Ireg s) B⁻¹ = ℛ.ptAt (Ireg s) B⁻¹ * Bt0
        rw [← ℛ.ptAt_mul_left hBt_Is, ← ℛ.ptAt_mul_right hBt_Is, hK.eq]
      have hBt_PR : Commute Bt0 (tagPProjEnv P k κ t * R) := by
        rw [hPR]; exact hBt_P.mul_right hBt_R'
      have hBt_bell : Commute Bt0 (ℛ.bellAt (Ireg s) (Oreg t)) :=
        (weightB_commute_of_commute ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
          (fun j => (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j)
            (Ireg_ne_Oreg s t)).symm)
          (fun M => (ℛ.op1_op2_commute (a := Ireg s) (b := Oreg t) (c := .ref)
            (Ireg_ne_Oreg s t) (by intro h; cases h) (by intro h; cases h)
            M (LC.bellProj (TC.Dat k))).symm)
          (fun j hj => ℛ.op2_commute_of_disjoint
            (a := Ireg s) (b := Oreg t) (c := .ref) (e := .slotIn j)
            (Ireg_ne_Oreg s t)
            (by intro h; cases h)
            (by intro h; cases h)
            (by rcases hj with hj | rfl
                · exact fun h => Finset.disjoint_left.mp hdisj hs (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
                · exact fun h => hst (Ireg_injective h))
            (by intro h; cases h)
            (by intro h; cases h) _ _)).symm
      have hBt_Eh : Commute Bt0 (ℛ.op1 (Oreg t) E₀)ᴴ := by
        rw [ℛ.op1_conjTranspose]; exact hBt_Ot E₀ᴴ
      have hE_rew : weightEAt ℛ (tagCProjEnv P k κ) (slotSet P (!π))
            (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀ =
          (ℛ.op1 (Oreg t) E₀)ᴴ * (tagPProjEnv P k κ t * R) *
            (tagCProjEnv P k κ s * tagPProjEnv P k κ t * ℛ.bellAt (Ireg s) (Oreg t)) *
            (tagPProjEnv P k κ t * R) * ℛ.op1 (Oreg t) E₀ := by
        have hcP_R : Commute (tagPProjEnv P k κ t) R :=
          weightRAt_commute_of_commute ℛ (slotSet P (!π)) hT (Ireg s) s lam
            (hT.tagP_commute_tagC t) (hT.tagP_commute_op1 t)
        have hcP_B : Commute (tagPProjEnv P k κ t) (ℛ.bellAt (Ireg s) (Oreg t)) :=
          commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t) (Ireg_ne_Oreg s t)
        have hcP_C : Commute (tagPProjEnv P k κ t) (tagCProjEnv P k κ s) :=
          hT.tagP_commute_tagC t s
        have hcP_E : Commute (tagPProjEnv P k κ t) (ℛ.op1 (Oreg t) E₀)ᴴ := by
          rw [ℛ.op1_conjTranspose]; exact hT.tagP_commute_op1 t (Oreg t) E₀ᴴ
        have hp : tagPProjEnv P k κ t * tagPProjEnv P k κ t = tagPProjEnv P k κ t :=
          hT.tagP_mul_self t
        symm
        simp only [weightEAt, weightPAt, Matrix.mul_assoc]
        refine congrArg ((ℛ.op1 (Oreg t) E₀)ᴴ * ·) ?_
        calc tagPProjEnv P k κ t * (R * (tagCProjEnv P k κ s *
                (tagPProjEnv P k κ t * (ℛ.bellAt (Ireg s) (Oreg t) *
                  (tagPProjEnv P k κ t * (R * ℛ.op1 (Oreg t) E₀))))))
            = R * (tagCProjEnv P k κ s *
                (tagPProjEnv P k κ t * (tagPProjEnv P k κ t *
                  (tagPProjEnv P k κ t * (ℛ.bellAt (Ireg s) (Oreg t) *
                    (R * ℛ.op1 (Oreg t) E₀)))))) := by
              rw [← Matrix.mul_assoc (tagPProjEnv P k κ t) R, hcP_R.eq,
                Matrix.mul_assoc R, ← Matrix.mul_assoc (tagPProjEnv P k κ t) (tagCProjEnv P k κ s),
                hcP_C.eq, Matrix.mul_assoc (tagCProjEnv P k κ s),
                ← Matrix.mul_assoc (ℛ.bellAt (Ireg s) (Oreg t)) (tagPProjEnv P k κ t),
                hcP_B.symm.eq]
              simp only [Matrix.mul_assoc]
          _ = R * (tagCProjEnv P k κ s *
                (tagPProjEnv P k κ t * (ℛ.bellAt (Ireg s) (Oreg t) *
                  (R * ℛ.op1 (Oreg t) E₀)))) := by
              rw [← Matrix.mul_assoc (tagPProjEnv P k κ t) (tagPProjEnv P k κ t), hp,
                ← Matrix.mul_assoc (tagPProjEnv P k κ t) (tagPProjEnv P k κ t), hp]
      rw [hE_rew]
      exact (((hBt_Eh.mul_right hBt_PR).mul_right
        ((hBt_C.mul_right hBt_P).mul_right hBt_bell)).mul_right hBt_PR).mul_right (hBt_Ot E₀)
    · have h0 : weightRAt ℛ (tagCProjEnv P k κ) (slotSet P (!π)) (Ireg s) s lam = 0 := by
        simp only [weightRAt, bellResolventAt, retSumAt]
        rw [Matrix.nonsing_inv_apply_not_isUnit _ hAdet, map_zero]
      have hE0 : weightEAt ℛ (tagCProjEnv P k κ) (slotSet P (!π))
            (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀ = 0 := by
        simp only [weightEAt, h0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hE0]; exact Commute.zero_right _

set_option maxHeartbeats 800000 in
private theorem weightEAt_commute_avOut_weightB_env {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) :
    Commute (weightB (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ D₀ t)
      ((refEnvRegs P.L k κ).avAt (Oreg t)
        (weightEAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π))
          (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀)) := by
  let ℛ := refEnvRegs P.L k κ
  let hT := refEnvTagProjData P k κ
  have hM : ∀ A, Commute (weightB ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t)
      (ℛ.op1 (Oreg t) A) := fun A =>
    (weightB_commute_of_commute ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
      (fun j => (hT.tagP_commute_op1 j (Oreg t) A).symm)
      (fun B => ℛ.op1_commute (by intro h; cases h) _ _)
      (fun j _ => ℛ.op1_op2_commute (a := .ref) (b := .slotIn j) (c := Oreg t)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        A (LC.bellProj (TC.Dat k)))).symm
  have hE := weightEAt_commute_weightB_env (κ := κ) P π θ lam D₀ E₀ (t := t) hs
  change weightB ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t *
      ℛ.avAt (Oreg t) (weightEAt ℛ (tagCProjEnv P k κ) (slotSet P (!π))
        (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀) =
    ℛ.avAt (Oreg t) (weightEAt ℛ (tagCProjEnv P k κ) (slotSet P (!π))
      (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀) *
      weightB ℛ (tagPProjEnv P k κ) (slotSet P π) θ D₀ t
  rw [← ℛ.avAt_mul_left hM, ← ℛ.avAt_mul_right hM, hE.eq]

end LAppWeightsDefAux

theorem Bt_commute_Est (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) : Commute (Bt P k κ π θ D₀ t) (Est P k κ π lam E₀ s t) := by
  have hB : Bt P k κ π θ D₀ t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      weightB (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ D₀ t := by
    simp only [Bt, show tagPProj P k κ = fun j => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      tagPProjEnv P k κ j from funext fun j => tagPProj_eq_one_kron P j]
    exact LAppWeightsDefAux.weightB_cfg_eq_one_kron _ _ _ _ _ _ _ _ _
  have hE : Est P k κ π lam E₀ s t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      weightEAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π))
        (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀ := by
    simp only [Est,
      show tagCProj P k κ = fun i => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
        tagCProjEnv P k κ i from funext fun i => tagCProj_eq_one_kron P i,
      tagPProj_eq_one_kron]
    exact LAppWeightsDefAux.weightEAt_cfg_eq_one_kron _ _ _ _ _ _
      (by intro h; cases h) (by intro h; cases h) _ _ _ _
  rw [hB, hE]
  change ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (LAppWeightsDefAux.weightEAt_commute_weightB_env P π θ lam D₀ E₀ hs).eq]

theorem Bt_commute_avOut_Est (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) :
    Commute (Bt P k κ π θ D₀ t) ((psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t)) := by
  have hB : Bt P k κ π θ D₀ t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      weightB (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ D₀ t := by
    simp only [Bt, show tagPProj P k κ = fun j => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      tagPProjEnv P k κ j from funext fun j => tagPProj_eq_one_kron P j]
    exact LAppWeightsDefAux.weightB_cfg_eq_one_kron _ _ _ _ _ _ _ _ _
  have hE : Est P k κ π lam E₀ s t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
      weightEAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π))
        (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s lam E₀ := by
    simp only [Est,
      show tagCProj P k κ = fun i => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
        tagCProjEnv P k κ i from funext fun i => tagCProj_eq_one_kron P i,
      tagPProj_eq_one_kron]
    exact LAppWeightsDefAux.weightEAt_cfg_eq_one_kron _ _ _ _ _ _
      (by intro h; cases h) (by intro h; cases h) _ _ _ _
  rw [hB, hE, show (psiRegs P k κ).avAt (Oreg t) ((1 : CMatrix _) ⊗ₖ _) =
      (1 : CMatrix _) ⊗ₖ (refEnvRegs P.L k κ).avAt (Oreg t) _ from
    LAppWeightsDefAux.cfg_avAt_one_kron _ _ _ _ (by intro h; cases h) _]
  change ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (LAppWeightsDefAux.weightEAt_commute_avOut_weightB_env P π θ lam D₀ E₀ hs).eq]

end PsiWeights

/-! ### `RefEnv` weights, Kronecker lifting and `SuppLE` (`LAppMeanLow`, `LAppNormLow`, `LAppDerivLow`) -/

section RefEnvWeights

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- `L_t` on `LC.Ref k × LowEnv P k κ`. -/
def LtEnv (t : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightL (refEnvRegs P.L k κ) (tagPProjEnv P k κ) t

variable (k κ) in
/-- `K_t` on `LC.Ref k × LowEnv P k κ`. -/
def KtEnv (π : Bool) (θ : ℝ) (t : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightK (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ t

variable (k κ) in
/-- `B_t` on `LC.Ref k × LowEnv P k κ`. -/
def BtEnv (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightB (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π) θ D₀ t

variable (k κ) in
/-- `R_s` on `LC.Ref k × LowEnv P k κ`. -/
def RsEnv (π : Bool) (lam : ℝ) (s : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightRAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π)) (Ireg s) s lam

variable (k κ) in
/-- `P_{st}` on `LC.Ref k × LowEnv P k κ`. -/
def PstEnv (s t : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightPAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (Ireg s) (Oreg t) (tagPProjEnv P k κ t) s

variable (k κ) in
/-- `E_{st}` on `LC.Ref k × LowEnv P k κ`. -/
def EstEnv (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  weightEAt (refEnvRegs P.L k κ) (tagCProjEnv P k κ) (slotSet P (!π)) (Ireg s) (Oreg t)
    (tagPProjEnv P k κ t) s lam E₀

theorem Lt_eq_one_kron (t : Fin P.L) :
    Lt P k κ t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ LtEnv P k κ t := by
  simp only [Lt, LtEnv, show tagPProj P k κ = fun j => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagPProjEnv P k κ j from funext fun j => tagPProj_eq_one_kron P j]
  exact LAppWeightsDefAux.weightL_cfg_eq_one_kron _ _ _ _ _ t

theorem Kt_eq_one_kron (π : Bool) (θ : ℝ) (t : Fin P.L) :
    Kt P k κ π θ t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ KtEnv P k κ π θ t := by
  simp only [Kt, KtEnv, show tagPProj P k κ = fun j => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagPProjEnv P k κ j from funext fun j => tagPProj_eq_one_kron P j]
  exact LAppWeightsDefAux.weightK_cfg_eq_one_kron _ _ _ _ _ _ _ t

theorem Bt_eq_one_kron (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    Bt P k κ π θ D₀ t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ BtEnv P k κ π θ D₀ t := by
  simp only [Bt, BtEnv, show tagPProj P k κ = fun j => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagPProjEnv P k κ j from funext fun j => tagPProj_eq_one_kron P j]
  exact LAppWeightsDefAux.weightB_cfg_eq_one_kron _ _ _ _ _ _ _ _ t

theorem Rs_eq_one_kron (π : Bool) (lam : ℝ) (s : Fin P.L) :
    Rs P k κ π lam s = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ RsEnv P k κ π lam s := by
  simp only [Rs, RsEnv, show tagCProj P k κ = fun i => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagCProjEnv P k κ i from funext fun i => tagCProj_eq_one_kron P i]
  exact LAppWeightsDefAux.weightRAt_cfg_eq_one_kron _ _ _ _ _ _ (by intro h; cases h) s lam

theorem Pst_eq_one_kron (s t : Fin P.L) :
    Pst P k κ s t = (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ PstEnv P k κ s t := by
  simp only [Pst, PstEnv, show tagCProj P k κ = fun i => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagCProjEnv P k κ i from funext fun i => tagCProj_eq_one_kron P i, tagPProj_eq_one_kron]
  exact LAppWeightsDefAux.weightPAt_cfg_eq_one_kron _ _ _ _ _
    (by intro h; cases h) (by intro h; cases h) _ s

theorem Est_eq_one_kron (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    Est P k κ π lam E₀ s t =
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ EstEnv P k κ π lam E₀ s t := by
  simp only [Est, EstEnv, show tagCProj P k κ = fun i => (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
    tagCProjEnv P k κ i from funext fun i => tagCProj_eq_one_kron P i, tagPProj_eq_one_kron]
  exact LAppWeightsDefAux.weightEAt_cfg_eq_one_kron _ _ _ _ _ _
    (by intro h; cases h) (by intro h; cases h) _ s lam E₀

theorem avOut_Est_eq_one_kron (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    (psiRegs P k κ).avAt (Oreg t) (Est P k κ π lam E₀ s t) =
      (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ
        (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) := by
  rw [Est_eq_one_kron P π lam E₀ s t]
  exact LAppWeightsDefAux.cfg_avAt_one_kron (psiOutLens P k) (refDataLens k)
    (psiOutLens_lawful P k) (refDataLens_lawful k) (by intro h; cases h) _

theorem BtEnv_le_one (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1)
    (t : Fin P.L) : BtEnv P k κ π θ D₀ t ≤ 1 :=
  weightB_le_one _ _ _ (tagPProjEnv_isHermitian P) (tagPProjEnv_mul_self P)
    (tagPProjEnv_commute_op1 P) hθ hD t

theorem BtEnv_posSemidef (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    (BtEnv P k κ π θ D₀ t).PosSemidef :=
  weightB_posSemidef _ _ _ (tagPProjEnv_isHermitian P) (tagPProjEnv_mul_self P)
    (tagPProjEnv_commute_op1 P) hθ D₀ t

theorem sum_BtEnv_le (π : Bool) {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, BtEnv P k κ π θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
  sum_weightB_le _ _ _ (tagPProjEnv_isHermitian P) (tagPProjEnv_mul_self P)
    (tagPProjEnv_commute_op1 P) hθ hD

theorem sum_BtEnv_sq_le (π : Bool) {θ : ℝ} (hθ : 0 < θ) {D₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) :
    ∑ t ∈ slotSet P π, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t ≤
      (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
  sum_weightB_sq_le _ _ _ (tagPProjEnv_isHermitian P) (tagPProjEnv_mul_self P)
    (tagPProjEnv_commute_op1 P) hθ hD

theorem RsEnv_bounds (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    0 ≤ RsEnv P k κ π lam s ∧
      RsEnv P k κ π lam s ≤ ((1 + lam : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
  weightRAt_bounds _ _ (refEnvTagProjData P k κ) (Ireg s) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam

theorem EstEnv_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) : (EstEnv P k κ π lam E₀ s t).PosSemidef :=
  weightEAt_posSemidef _ _ (refEnvTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProjEnv_isHermitian P t) (tagPProjEnv_mul_self P t)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) (tagPProjEnv_commute_op1 P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam E₀

theorem sum_EstEnv_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (t : Fin P.L) :
    ∑ s ∈ (slotSet P (!π)).filter (· < t), EstEnv P k κ π lam E₀ s t ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
  sum_weightEAt_le _ _ (refEnvTagProjData P k κ) (fun i _ => (Ireg_ne_Oreg i t).symm)
    (tagPProjEnv_isHermitian P t) (tagPProjEnv_mul_self P t)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) (tagPProjEnv_commute_op1 P t)
    hlam hE t

theorem avOut_EstEnv (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) =
      (4 ^ k : ℂ)⁻¹ • (tagCProjEnv P k κ s * tagPProjEnv P k κ t * RsEnv P k κ π lam s *
        (refEnvRegs P.L k κ).op1 (Ireg s) (E₀ * E₀ᴴ)ᵀ * RsEnv P k κ π lam s) :=
  avOut_weightEAt _ _ (refEnvTagProjData P k κ) (Ireg_ne_Oreg s t)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) (tagPProjEnv_commute_op1 P t)
    (tagPProjEnv_mul_op1_slotOut_one P t) s
    (fun i _ => (Ireg_ne_Oreg i t).symm) lam E₀

theorem avOut_EstEnv_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s t : Fin P.L) :
    (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) ≤
      (((1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
  avOut_weightEAt_le _ _ (refEnvTagProjData P k κ) (Ireg_ne_Oreg s t)
    (tagPProjEnv_isHermitian P t) (tagPProjEnv_mul_self P t)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) (tagPProjEnv_commute_op1 P t)
    (tagPProjEnv_mul_op1_slotOut_one P t) s
    (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)
    (fun i _ => (Ireg_ne_Oreg i t).symm) hlam hE

theorem BtEnv_commute_EstEnv (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) :
    Commute (BtEnv P k κ π θ D₀ t) (EstEnv P k κ π lam E₀ s t) :=
  LAppWeightsDefAux.weightEAt_commute_weightB_env P π θ lam D₀ E₀ hs

theorem BtEnv_commute_avOut_EstEnv (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s t : Fin P.L} (hs : s ∈ slotSet P (!π)) :
    Commute (BtEnv P k κ π θ D₀ t)
      ((refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) :=
  LAppWeightsDefAux.weightEAt_commute_avOut_weightB_env P π θ lam D₀ E₀ hs

theorem tagPProjEnv_mul_BtEnv (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t = BtEnv P k κ π θ D₀ t :=
  tagP_mul_weightB _ _ (refEnvTagProjData P k κ) θ D₀ t

theorem tagCProjEnv_mul_EstEnv (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    tagCProjEnv P k κ s * EstEnv P k κ π lam E₀ s t = EstEnv P k κ π lam E₀ s t :=
  tagC_mul_weightEAt _ _ (refEnvTagProjData P k κ)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) s lam E₀

theorem tagPProjEnv_mul_EstEnv (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s t : Fin P.L) :
    tagPProjEnv P k κ t * EstEnv P k κ π lam E₀ s t = EstEnv P k κ π lam E₀ s t :=
  pTag_mul_weightEAt _ _ (refEnvTagProjData P k κ) (tagPProjEnv_mul_self P t)
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i) (tagPProjEnv_commute_op1 P t)
    s lam E₀

namespace LAppWeightsDefAux

private theorem isSuppLE_KtEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (t : Fin P.L) : IsSuppLE t (KtEnv P k κ π θ t) := by
  refine isSuppLE_inv (isSuppLE_add (isSuppLE_one t) (isSuppLE_smul _ (isSuppLE_sum _ fun j hj => ?_)))
  have hjt : j ≤ t := le_of_lt (Finset.mem_filter.mp hj).2
  exact isSuppLE_mul (isSuppLE_tagPProjEnv P hjt)
    (isSuppLE_bellAt t (by intro h; cases h) trivial hjt)

private theorem isSuppLE_BtEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) :
    IsSuppLE t (BtEnv P k κ π θ D₀ t) := by
  have hD := isSuppLE_op1 (k := k) (κ := κ) t (a := .ref) trivial D₀
  have hK := isSuppLE_KtEnv (k := k) (κ := κ) P π θ t
  have hL : IsSuppLE t (LtEnv P k κ t) :=
    isSuppLE_mul (isSuppLE_tagPProjEnv P le_rfl)
      (isSuppLE_bellAt t (by intro h; cases h) trivial le_rfl)
  exact isSuppLE_mul (isSuppLE_mul (isSuppLE_mul (isSuppLE_mul (isSuppLE_conjTranspose hD) hK) hL) hK) hD

private theorem isSuppLE_RsEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s : Fin P.L) : IsSuppLE s (RsEnv P k κ π lam s) := by
  refine isSuppLE_ptAt s (a := Ireg s) le_rfl
    (isSuppLE_inv (isSuppLE_add (isSuppLE_one s) (isSuppLE_smul _ (isSuppLE_sum _ fun i hi => ?_))))
  have his : i < s := (Finset.mem_filter.mp hi).2
  exact isSuppLE_mul (isSuppLE_tagCProjEnv P his.le)
    (isSuppLE_bellAt s (fun h => (ne_of_lt his) (Ireg_injective h).symm) le_rfl his.le)

private theorem isSuppLE_EstEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) {s t : Fin P.L} (hst : s ≤ t) :
    IsSuppLE t (EstEnv P k κ π lam E₀ s t) := by
  have hE := isSuppLE_op1 (k := k) (κ := κ) t (a := Oreg t) le_rfl E₀
  have hR := isSuppLE_mono hst (isSuppLE_RsEnv (k := k) (κ := κ) P π lam s)
  have hP : IsSuppLE t (PstEnv P k κ s t) :=
    isSuppLE_mul (isSuppLE_mul (isSuppLE_tagCProjEnv P hst) (isSuppLE_tagPProjEnv P le_rfl))
      (isSuppLE_bellAt t (Ireg_ne_Oreg s t) hst le_rfl)
  exact isSuppLE_mul (isSuppLE_mul (isSuppLE_mul (isSuppLE_mul (isSuppLE_conjTranspose hE) hR) hP) hR) hE

end LAppWeightsDefAux

/-- `KtEnv` is supported on `Ref` and slots `≤ t` (definitionally `LC.SuppLE t`). -/
theorem KtEnv_suppLE (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L)
    (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    KtEnv P k κ π θ t (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        KtEnv P k κ π θ t (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0 :=
  LAppWeightsDefAux.isSuppLE_KtEnv P π θ t r₁ r₂ e₁ e₂

/-- `BtEnv` is supported on `Ref` and slots `≤ t` (definitionally `LC.SuppLE t`). -/
theorem BtEnv_suppLE (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L)
    (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    BtEnv P k κ π θ D₀ t (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        BtEnv P k κ π θ D₀ t (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0 :=
  LAppWeightsDefAux.isSuppLE_BtEnv P π θ D₀ t r₁ r₂ e₁ e₂

/-- `RsEnv` is supported on `Ref` and slots `≤ s` (definitionally `LC.SuppLE s`). -/
theorem RsEnv_suppLE (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L)
    (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    RsEnv P k κ π lam s (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        RsEnv P k κ π lam s (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none)
      else 0 :=
  LAppWeightsDefAux.isSuppLE_RsEnv P π lam s r₁ r₂ e₁ e₂

/-- For `s ≤ t`, `EstEnv s t` is supported on `Ref` and slots `≤ t` (definitionally `LC.SuppLE t`). -/
theorem EstEnv_suppLE (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    {s t : Fin P.L} (hst : s ≤ t) (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    EstEnv P k κ π lam E₀ s t (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        EstEnv P k κ π lam E₀ s t (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0 :=
  LAppWeightsDefAux.isSuppLE_EstEnv P π lam E₀ hst r₁ r₂ e₁ e₂

/-- For `s ≤ t`, `av_{O_t} EstEnv s t` is supported on `Ref` and slots `≤ t` (definitionally
`LC.SuppLE t`). -/
theorem avOut_EstEnv_suppLE (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    {s t : Fin P.L} (hst : s ≤ t) (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)
          (r₁, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (t : ℕ) + 1 then e₂ j else none)
      else 0 :=
  LAppWeightsDefAux.isSuppLE_avAt t (a := Oreg t) le_rfl
    (LAppWeightsDefAux.isSuppLE_EstEnv P π lam E₀ hst) r₁ r₂ e₁ e₂

end RefEnvWeights

/-! ### Auxiliary-`Y` operator `D_s` for `LAppNormLow` (`[L23]`, `weights.tex` line 253) -/

section AuxY

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **`D_s = E_Yᴴ R_s (Π^C_s Φ_{I_s Y}) R_s E_Y`** of `weights.tex` line 253 on `RefEnvYCfg`
(where `Y` sits at address `.out`). -/
def DsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    CMatrix (RefEnvYCfg P k κ) :=
  weightEAt (refEnvYRegs P k κ) (tagCProjRefEnvY P k κ) (slotSet P (!π)) (Ireg s) .out 1 s lam E₀

theorem DsAux_eq_Rs_bell_Rs (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    DsAux P k κ π lam E₀ s =
      ((refEnvYRegs P k κ).op1 .out E₀)ᴴ *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) *
        (tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).bellAt (Ireg s) .out) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) *
        (refEnvYRegs P k κ).op1 .out E₀ := by
  have hR : weightRAt (refEnvYRegs P k κ) (tagCProjRefEnvY P k κ) (slotSet P (!π)) (Ireg s) s lam =
      (1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s :=
    LAppWeightsDefAux.weightRAt_cfg_eq_one_kron _ _ _ _ _ _ (by intro h; cases h) s lam
  simp only [DsAux, weightEAt, weightPAt, Matrix.mul_one, hR]

theorem DsAux_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : (DsAux P k κ π lam E₀ s).PosSemidef :=
  weightEAt_posSemidef _ _ (refEnvYTagProjData P k κ) (by intro h; cases h)
    Matrix.isHermitian_one (Matrix.one_mul 1) (fun _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) s
    (fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam E₀

theorem DsAux_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (s : Fin P.L) :
    DsAux P k κ π lam E₀ s ≤ (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) :=
  weightEAt_le _ _ (refEnvYTagProjData P k κ) (by intro h; cases h)
    Matrix.isHermitian_one (Matrix.one_mul 1) (fun _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) s
    (fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm) hlam hE

theorem sum_DsAux_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), DsAux P k κ π lam E₀ s ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) :=
  sum_weightEAt_le_univ _ _ (refEnvYTagProjData P k κ) (fun _ _ h => by cases h)
    Matrix.isHermitian_one (Matrix.one_mul 1) (fun _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) hlam hE

theorem avY_DsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) =
      (4 ^ k : ℂ)⁻¹ • (tagCProjRefEnvY P k κ s *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) *
        (refEnvYRegs P k κ).op1 (Ireg s) (E₀ * E₀ᴴ)ᵀ *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s)) := by
  have h := avOut_weightEAt (refEnvYRegs P k κ) (slotSet P (!π)) (refEnvYTagProjData P k κ)
    (cAddr := Ireg s) (outAddr := .out) (by intro h; cases h)
    (fun _ => Commute.one_left _) (fun _ _ => Commute.one_left _)
    (by rw [Matrix.one_mul, refEnvYRegs_op1_out_one]) s (fun _ _ h => by cases h) lam E₀
  have hR : weightRAt (refEnvYRegs P k κ) (tagCProjRefEnvY P k κ) (slotSet P (!π)) (Ireg s) s lam =
      (1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s :=
    LAppWeightsDefAux.weightRAt_cfg_eq_one_kron (TC.Lens.whole (V := TC.Dat k)) (refDataLens k)
      TC.Lens.Lawful.whole (refDataLens_lawful k) (tagCProjEnv P k κ) (slotSet P (!π))
      (by intro h; cases h) s lam
  change (refEnvYRegs P k κ).avAt .out
    (weightEAt (refEnvYRegs P k κ) (tagCProjRefEnvY P k κ) (slotSet P (!π))
      (Ireg s) .out 1 s lam E₀) = _
  dsimp only [refEnvYTagProjData] at h
  rw [h, Matrix.mul_one, hR]

theorem avY_DsAux_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) ≤
      (((1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) :=
  avOut_weightEAt_le _ _ (refEnvYTagProjData P k κ) (by intro h; cases h)
    Matrix.isHermitian_one (Matrix.one_mul 1) (fun _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) (by rw [Matrix.one_mul, refEnvYRegs_op1_out_one]) s
    (fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)
    (fun _ _ h => by cases h) hlam hE

set_option maxHeartbeats 800000 in
theorem DsAux_commute_op1_slotOut (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (s s' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (DsAux P k κ π lam E₀ s) ((refEnvYRegs P k κ).op1 (Oreg s') A) := by
  let ℛ := refEnvYRegs P k κ
  let hT := refEnvYTagProjData P k κ
  have hE : Commute (ℛ.op1 .out E₀) (ℛ.op1 (Oreg s') A) := ℛ.op1_commute (by intro h; cases h) _ _
  have hEh : Commute (ℛ.op1 .out E₀)ᴴ (ℛ.op1 (Oreg s') A) := by
    rw [ℛ.op1_conjTranspose]; exact ℛ.op1_commute (by intro h; cases h) _ _
  have hR : Commute (weightRAt ℛ (tagCProjRefEnvY P k κ) (slotSet P (!π)) (Ireg s) s lam)
      (ℛ.op1 (Oreg s') A) :=
    weightRAt_commute_op1 ℛ (slotSet P (!π)) hT (Ireg s) s lam (by intro h; cases h)
      (fun _ _ h => by cases h) A
  have hP : Commute (weightPAt ℛ (tagCProjRefEnvY P k κ) (Ireg s) .out 1 s)
      (ℛ.op1 (Oreg s') A) := by
    rw [weightPAt, Matrix.mul_one]
    exact (hT.tagC_commute_op1 s (Oreg s') A).mul_left
      (ℛ.op1_op2_commute (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) A _).symm
  exact (((hEh.mul_left hR).mul_left hP).mul_left hR).mul_left hE

end AuxY

/-! ### `MidCfg` weights, diagonal tag slices, and `braFO` intertwining (`LAppFirstTerm`, `LAppDyadic`, `LAppRetained`) -/

section MidWeights

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- `L_t` on `MidCfg P k κ`. -/
def LtMid (t : Fin P.L) : CMatrix (MidCfg P k κ) :=
  weightL (midRegs P k κ) (tagPProjMid P k κ) t

variable (k κ) in
/-- `K_t` on `MidCfg P k κ`. -/
def KtMid (π : Bool) (θ : ℝ) (t : Fin P.L) : CMatrix (MidCfg P k κ) :=
  weightK (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ t

variable (k κ) in
/-- `B_t` on `MidCfg P k κ`. -/
def BtMid (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L) : CMatrix (MidCfg P k κ) :=
  weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ t

variable (k κ) in
/-- `R_s` on `MidCfg P k κ`, with center `I_s` at address `.out`. -/
def RsMid (π : Bool) (lam : ℝ) (s : Fin P.L) : CMatrix (MidCfg P k κ) :=
  weightRAt (midRegs P k κ) (tagCProjMid P k κ) (slotSet P (!π)) .out s lam

theorem RsMid_bounds (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    0 ≤ RsMid P k κ π lam s ∧
      RsMid P k κ π lam s ≤ ((1 + lam : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) :=
  weightRAt_bounds _ _ (midTagProjData P k κ) .out s (fun _ _ h => by cases h) hlam

theorem RsMid_isHermitian (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    (RsMid P k κ π lam s).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (RsMid_bounds P π hlam s).1).isHermitian

private theorem tagBlockProj_diag_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (pred : Ω → Fin L → Bool)
    (tag : Fin L → CMatrix Ω)
    (htag : ∀ i, tag i = Matrix.diagonal fun ω => if pred ω i then (1 : ℂ) else 0)
    (hcomm : ∀ i j, Commute (tag i) (tag j))
    (S U : Finset (Fin L)) :
    tagBlockProj tag hcomm S U =
      Matrix.diagonal fun ω => if ∀ i ∈ S, pred ω i = true ↔ i ∈ U then (1 : ℂ) else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [tagBlockProj_empty]
    ext ω ω'
    by_cases h : ω = ω' <;> simp [h, Matrix.one_apply, Matrix.diagonal_apply]
  | insert a S ha ih =>
    rw [tagBlockProj_insert tag hcomm ha U, ih, htag a]
    have hfac : (if a ∈ U then Matrix.diagonal (fun ω => if pred ω a then (1 : ℂ) else 0)
          else 1 - Matrix.diagonal (fun ω => if pred ω a then (1 : ℂ) else 0)) =
        Matrix.diagonal fun ω => if pred ω a = true ↔ a ∈ U then (1 : ℂ) else 0 := by
      ext ω ω'
      by_cases h : ω = ω'
      · subst h
        by_cases haU : a ∈ U <;> by_cases hpa : pred ω a = true <;>
          simp [haU, hpa, Matrix.diagonal_apply]
      · by_cases haU : a ∈ U <;> simp [haU, h, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hfac, Matrix.diagonal_mul_diagonal]
    congr 1; funext ω
    by_cases h1 : pred ω a = true ↔ a ∈ U <;>
      by_cases h2 : ∀ i ∈ S, pred ω i = true ↔ i ∈ U <;>
      simp [h1, h2]

theorem tagBlockProj_tagCProjMid_eq_diag (S : Finset (Fin P.L)) {U : Finset (Fin P.L)}
    (hUS : U ⊆ S) :
    tagBlockProj (midTagProjData P k κ).tagC (midTagProjData P k κ).tagC_commute_tagC S U =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if S.filter (fun i => isSlotTagC P i (ω'.2.2 i)) = U then 1 else 0 := by
  have hdiag : ∀ i, (midTagProjData P k κ).tagC i =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagC P i (ω'.2.2 i) then 1 else 0 := by
    intro i; ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [midTagProjData, tagCProjMid, tagCProjEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · have h2 : ω₁.2 ≠ ω₂.2 := fun h2 => h (Prod.ext h1 h2)
        simp [midTagProjData, tagCProjMid, tagCProjEnv, h, h2]
      · simp [midTagProjData, tagCProjMid, tagCProjEnv, h, h1]
  rw [tagBlockProj_diag_eq (fun ω' i => isSlotTagC P i (ω'.2.2 i)) _ hdiag _ S U]
  congr 1; funext ω'
  refine if_congr ?_ rfl rfl
  constructor
  · intro h; ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiS, hp⟩ => (h i hiS).mp hp, fun hiU => ⟨hUS hiU, (h i (hUS hiU)).mpr hiU⟩⟩
  · intro h i hiS
    have := Finset.ext_iff.mp h i
    simpa [hiS] using this

theorem tagBlockProj_tagPProjMid_eq_diag (S : Finset (Fin P.L)) {U : Finset (Fin P.L)}
    (hUS : U ⊆ S) :
    tagBlockProj (midTagProjData P k κ).tagP (midTagProjData P k κ).tagP_commute_tagP S U =
      Matrix.diagonal fun ω' : MidCfg P k κ =>
        if S.filter (fun i => isSlotTagP P i (ω'.2.2 i)) = U then 1 else 0 := by
  have hdiag : ∀ i, (midTagProjData P k κ).tagP i =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P i (ω'.2.2 i) then 1 else 0 := by
    intro i; ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [midTagProjData, tagPProjMid, tagPProjEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · have h2 : ω₁.2 ≠ ω₂.2 := fun h2 => h (Prod.ext h1 h2)
        simp [midTagProjData, tagPProjMid, tagPProjEnv, h, h2]
      · simp [midTagProjData, tagPProjMid, tagPProjEnv, h, h1]
  rw [tagBlockProj_diag_eq (fun ω' i => isSlotTagP P i (ω'.2.2 i)) _ hdiag _ S U]
  congr 1; funext ω'
  refine if_congr ?_ rfl rfl
  constructor
  · intro h; ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiS, hp⟩ => (h i hiS).mp hp, fun hiU => ⟨hUS hiU, (h i (hUS hiU)).mpr hiU⟩⟩
  · intro h i hiS
    have := Finset.ext_iff.mp h i
    simpa [hiS] using this

theorem braFO_mul_tagCProj_of_ne {s i : Fin P.L} (hi : i ≠ s) :
    braFO P k κ s * tagCProj P k κ i = tagCProjMid P k κ i * braFO P k κ s := by
  have hdiag : tagCProjMid P k κ i =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagC P i (ω'.2.2 i) then 1 else 0 := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [tagCProjMid, tagCProjEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · have h2 : ω₁.2 ≠ ω₂.2 := fun h2 => h (Prod.ext h1 h2)
        simp [tagCProjMid, tagCProjEnv, h, h2]
      · simp [tagCProjMid, tagCProjEnv, h, h1]
  rw [hdiag, tagCProj]
  ext ω' ω
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : braFO P k κ s ω' ω = 0
  · simp [h]
  · simp only [braFO, Matrix.of_apply, ite_eq_right_iff, inv_eq_zero, Complex.ofReal_eq_zero,
      Real.sqrt_eq_zero', not_le, not_forall, not_and] at h
    obtain ⟨⟨_, _, _, hupd, _⟩, _⟩ := h
    have he : ω'.2.2 i = ω.2.2 i := by rw [← hupd, Function.update_of_ne hi]
    rw [he, mul_comm]

theorem braFO_mul_tagPProj_of_ne {s j : Fin P.L} (hj : j ≠ s) :
    braFO P k κ s * tagPProj P k κ j = tagPProjMid P k κ j * braFO P k κ s := by
  have hdiag : tagPProjMid P k κ j =
      Matrix.diagonal fun ω' : MidCfg P k κ => if isSlotTagP P j (ω'.2.2 j) then 1 else 0 := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [tagPProjMid, tagPProjEnv]
    · by_cases h1 : ω₁.1 = ω₂.1
      · have h2 : ω₁.2 ≠ ω₂.2 := fun h2 => h (Prod.ext h1 h2)
        simp [tagPProjMid, tagPProjEnv, h, h2]
      · simp [tagPProjMid, tagPProjEnv, h, h1]
  rw [hdiag, tagPProj]
  ext ω' ω
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : braFO P k κ s ω' ω = 0
  · simp [h]
  · simp only [braFO, Matrix.of_apply, ite_eq_right_iff, inv_eq_zero, Complex.ofReal_eq_zero,
      Real.sqrt_eq_zero', not_le, not_forall, not_and] at h
    obtain ⟨⟨_, _, _, hupd, _⟩, _⟩ := h
    have he : ω'.2.2 j = ω.2.2 j := by rw [← hupd, Function.update_of_ne hj]
    rw [he, mul_comm]

private theorem rect_op_mul_apply_of_get {α β V : Type*} [Fintype α] [DecidableEq α] [Fintype V]
    {ℓ : TC.Lens α V} (hℓ : ℓ.Lawful) {a : α} {v : V} (ha : ℓ.get a = some v)
    (A : Matrix V V ℂ) (M : Matrix α β ℂ) (b : β) :
    (ℓ.op A * M) a b = ∑ v', A v v' * M (ℓ.set a v') b := by
  have hinj : Function.Injective (ℓ.set a) := fun v₁ v₂ h => by
    have := congrArg ℓ.get h
    rw [hℓ.get_set, hℓ.get_set, ha, Option.map_some, Option.map_some] at this
    exact Option.some.inj this
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (ℓ.set a) hinj _ _ ?_ ?_).symm
  · intro a' ha'
    have h0 : ℓ.op A a a' = 0 := by
      rw [TC.Lens.op_apply]
      cases hl : ℓ.link a a' with
      | none => rfl
      | some p =>
        have hs := ((TC.Lens.link_eq_some_iff hℓ).mp hl).2
        exact absurd ⟨p.2, hs⟩ ha'
    rw [h0, zero_mul]
  · intro v'; rw [TC.Lens.op_apply_set hℓ ha]

private theorem rect_op_mul_apply_of_get_eq_none {α β V : Type*} [Fintype α] [DecidableEq α]
    {ℓ : TC.Lens α V} {a : α} (ha : ℓ.get a = none)
    (A : Matrix V V ℂ) (M : Matrix α β ℂ) (b : β) : (ℓ.op A * M) a b = 0 := by
  simp [Matrix.mul_apply, TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none ha]

private theorem rect_mul_op_apply_of_get {α β V : Type*} [Fintype β] [DecidableEq β] [Fintype V]
    {ℓ : TC.Lens β V} (hℓ : ℓ.Lawful) {b : β} {v : V} (hb : ℓ.get b = some v)
    (A : Matrix V V ℂ) (M : Matrix α β ℂ) (a : α) :
    (M * ℓ.op A) a b = ∑ v', M a (ℓ.set b v') * A v' v := by
  have hinj : Function.Injective (ℓ.set b) := fun v₁ v₂ h => by
    have := congrArg ℓ.get h
    rw [hℓ.get_set, hℓ.get_set, hb, Option.map_some, Option.map_some] at this
    exact Option.some.inj this
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (ℓ.set b) hinj _ _ ?_ ?_).symm
  · intro b' hb'
    have h0 : ℓ.op A b' b = 0 := by
      rw [TC.Lens.op_apply]
      cases hl : ℓ.link b' b with
      | none => rfl
      | some p =>
        obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff hℓ).mp hl
        have hp2 : p.2 = v := Option.some.inj (by
          have := congrArg ℓ.get hs; rwa [hℓ.get_set, hg, Option.map_some, hb] at this)
        have h' : ℓ.set b p.1 = b' := by
          rw [← hs, hℓ.set_set, hℓ.set_get b' p.1 hg]
        exact absurd ⟨p.1, h'⟩ hb'
    rw [h0, mul_zero]
  · intro v'
    have hlk : ℓ.link (ℓ.set b v') b = some (v', v) :=
      (TC.Lens.link_eq_some_iff hℓ).mpr
        ⟨by rw [hℓ.get_set, hb, Option.map_some], by rw [hℓ.set_set, hℓ.set_get b v hb]⟩
    rw [TC.Lens.op_apply, hlk, Option.elim_some]

private theorem rect_mul_op_apply_of_get_eq_none {α β V : Type*} [Fintype β] [DecidableEq β]
    {ℓ : TC.Lens β V} {b : β} (hb : ℓ.get b = none)
    (A : Matrix V V ℂ) (M : Matrix α β ℂ) (a : α) : (M * ℓ.op A) a b = 0 := by
  simp [Matrix.mul_apply, TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hb]

theorem braFO_mul_op1_of_ne {s : Fin P.L} {a : TC.Addr P.L} (hout : a ≠ .out)
    (hin : a ≠ Ireg s) (ho : a ≠ Oreg s) (A : CMatrix (TC.Dat k)) :
    braFO P k κ s * (psiRegs P k κ).op1 a A = (midRegs P k κ).op1 a A * braFO P k κ s := by
  ext ω' ω
  have hgetL_eq : ∀ ω₀ : PsiCfg P k κ, ((psiRegs P k κ).lens a).get ω₀ = ((refEnvRegs P.L k κ).lens a).get ω₀.2 := fun ω₀ => by
    show (TC.cfgLens (psiOutLens P k) (refDataLens k) a).get ω₀ = _
    rw [TC.cfgLens_of_ne_out _ _ hout]; rfl
  have hgetR_eq : ∀ ω₀ : MidCfg P k κ, ((midRegs P k κ).lens a).get ω₀ = ((refEnvRegs P.L k κ).lens a).get ω₀.2 := fun ω₀ => by
    show (TC.cfgLens (midOutLens P k) (refDataLens k) a).get ω₀ = _
    rw [TC.cfgLens_of_ne_out _ _ hout]; rfl
  have hbra_get : ∀ (ω₁ : MidCfg P k κ) (ω₂ : PsiCfg P k κ), braFO P k κ s ω₁ ω₂ ≠ 0 →
      ((refEnvRegs P.L k κ).lens a).get ω₁.2 = ((refEnvRegs P.L k κ).lens a).get ω₂.2 := by
    intro ω₁ ω₂ h
    have hp : ω₁.1.2 = (ω₂.1.1.2, ω₂.1.2) ∧ ω₁.2.1 = ω₂.2.1 ∧ ω₁.2.2 s = none ∧
        Function.update ω₂.2.2 s none = ω₁.2.2 ∧
        ω₂.2.2 s = some (slotLab P s (.tagC ω₁.1.1 ω₂.1.1.1)) := by
      by_contra hnp
      exact h (by simp [braFO, hnp])
    rcases hp with ⟨_, h1, _, hupd, _⟩
    cases a with
    | out => exact absurd rfl hout
    | ref => simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, h1]
    | slotIn j =>
      have hjs : j ≠ s := fun he => hin (by rw [he])
      simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
        ← hupd, Function.update_of_ne hjs]
    | slotOut j =>
      have hjs : j ≠ s := fun he => ho (by rw [he])
      simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens, TC.Lens.pi,
        ← hupd, Function.update_of_ne hjs]
  have hbra_set_eq : ∀ (u' u : TC.Dat k),
      ((refEnvRegs P.L k κ).lens a).get ω.2 = some u →
      ((refEnvRegs P.L k κ).lens a).get ω'.2 = some u' →
      braFO P k κ s ω' (((psiRegs P k κ).lens a).set ω u') =
        braFO P k κ s (((midRegs P k κ).lens a).set ω' u) ω := by
    intro u' u hgu hgu'
    have hsetL : ((psiRegs P k κ).lens a).set ω u' =
        (ω.1, ((refEnvRegs P.L k κ).lens a).set ω.2 u') := by
      show (TC.cfgLens (psiOutLens P k) (refDataLens k) a).set ω u' = _
      rw [TC.cfgLens_of_ne_out _ _ hout]; rfl
    have hsetR : ((midRegs P k κ).lens a).set ω' u =
        (ω'.1, ((refEnvRegs P.L k κ).lens a).set ω'.2 u) := by
      show (TC.cfgLens (midOutLens P k) (refDataLens k) a).set ω' u = _
      rw [TC.cfgLens_of_ne_out _ _ hout]; rfl
    rw [hsetL, hsetR]
    simp only [braFO, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rcases ω with ⟨x, r, e⟩; rcases ω' with ⟨x', r', e'⟩
    cases a with
    | out => exact absurd rfl hout
    | ref =>
      rcases r with ⟨c, d, h⟩; rcases r' with ⟨c', d', h'⟩
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.fst, refDataLens_get,
        refDataLens_set, Option.some.injEq] at hgu hgu' ⊢
      subst hgu hgu'
      simp [Prod.mk.injEq]
    | slotIn j =>
      have hjs : j ≠ s := fun he => hin (by rw [he])
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
        TC.Lens.pi]
      have hl : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).Lawful :=
        TC.Lens.Lawful.option TC.HasData.inField_lawful
      have hgu1 : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).get (e j) = some u := hgu
      have hgu'1 : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).get (e' j) = some u' := hgu'
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have hupd_eq : ∀ i, i ≠ j → Function.update e s none i = e' i := fun i hij => by
          have := congrFun h4 i
          by_cases his : i = s
          · subst his; simp [h3]
          · simpa [Function.update_of_ne his, Function.update_of_ne hij] using this
        have hj_eq : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e j) u' = e' j := by
          have := congrFun h4 j; simpa [Function.update_of_ne hjs] using this
        have hj_back : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e' j) u = e j := by
          rw [← hj_eq, hl.set_set, hl.set_get _ _ hgu1]
        refine ⟨h1, h2, by rwa [Function.update_of_ne hjs.symm], funext fun i => ?_,
          by rwa [Function.update_of_ne hjs.symm] at h5⟩
        by_cases hij : i = j
        · subst hij; simp [hj_back, Function.update_of_ne hjs]
        · rw [Function.update_of_ne hij, hupd_eq i hij]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have hupd_eq : ∀ i, i ≠ j → Function.update e s none i = e' i := fun i hij => by
          have := congrFun h4 i; rwa [Function.update_of_ne hij] at this
        have hj_eq : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e' j) u = e j := by
          have := congrFun h4 j; simpa [Function.update_of_ne hjs] using this.symm
        have hj_fwd : (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e j) u' = e' j := by
          rw [← hj_eq, hl.set_set, hl.set_get _ _ hgu'1]
        refine ⟨h1, h2, by rwa [Function.update_of_ne hjs.symm] at h3, funext fun i => ?_,
          by rwa [Function.update_of_ne hjs.symm]⟩
        by_cases hij : i = j
        · subst hij; simp [hj_fwd, Function.update_of_ne hjs]
        · by_cases his : i = s
          · subst his; simp [Function.update_of_ne hjs.symm] at h3; simp [h3]
          · simp [Function.update_of_ne his, Function.update_of_ne hij]
            have := hupd_eq i hij; simpa [Function.update_of_ne his] using this
    | slotOut j =>
      have hjs : j ≠ s := fun he => ho (by rw [he])
      simp only [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotOutLens,
        TC.Lens.pi]
      have hl : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).Lawful :=
        TC.Lens.Lawful.option TC.HasData.outField_lawful
      have hgu1 : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).get (e j) = some u := hgu
      have hgu'1 : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).get (e' j) = some u' := hgu'
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have hupd_eq : ∀ i, i ≠ j → Function.update e s none i = e' i := fun i hij => by
          have := congrFun h4 i
          by_cases his : i = s
          · subst his; simp [h3]
          · simpa [Function.update_of_ne his, Function.update_of_ne hij] using this
        have hj_eq : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e j) u' = e' j := by
          have := congrFun h4 j; simpa [Function.update_of_ne hjs] using this
        have hj_back : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e' j) u = e j := by
          rw [← hj_eq, hl.set_set, hl.set_get _ _ hgu1]
        refine ⟨h1, h2, by rwa [Function.update_of_ne hjs.symm], funext fun i => ?_,
          by rwa [Function.update_of_ne hjs.symm] at h5⟩
        by_cases hij : i = j
        · subst hij; simp [hj_back, Function.update_of_ne hjs]
        · rw [Function.update_of_ne hij, hupd_eq i hij]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have hupd_eq : ∀ i, i ≠ j → Function.update e s none i = e' i := fun i hij => by
          have := congrFun h4 i; rwa [Function.update_of_ne hij] at this
        have hj_eq : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e' j) u = e j := by
          have := congrFun h4 j; simpa [Function.update_of_ne hjs] using this.symm
        have hj_fwd : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k))).set (e j) u' = e' j := by
          rw [← hj_eq, hl.set_set, hl.set_get _ _ hgu'1]
        refine ⟨h1, h2, by rwa [Function.update_of_ne hjs.symm] at h3, funext fun i => ?_,
          by rwa [Function.update_of_ne hjs.symm]⟩
        by_cases hij : i = j
        · subst hij; simp [hj_fwd, Function.update_of_ne hjs]
        · by_cases his : i = s
          · subst his; simp [Function.update_of_ne hjs.symm] at h3; simp [h3]
          · simp [Function.update_of_ne his, Function.update_of_ne hij]
            have := hupd_eq i hij; simpa [Function.update_of_ne his] using this
  rw [show (psiRegs P k κ).op1 a A = ((psiRegs P k κ).lens a).op A from rfl,
    show (midRegs P k κ).op1 a A = ((midRegs P k κ).lens a).op A from rfl]
  cases hgu : ((refEnvRegs P.L k κ).lens a).get ω.2 with
  | none =>
    cases hgu' : ((refEnvRegs P.L k κ).lens a).get ω'.2 with
    | none =>
      rw [rect_mul_op_apply_of_get_eq_none ((hgetL_eq ω).trans hgu),
        rect_op_mul_apply_of_get_eq_none ((hgetR_eq ω').trans hgu')]
    | some u' =>
      rw [rect_mul_op_apply_of_get_eq_none ((hgetL_eq ω).trans hgu),
        rect_op_mul_apply_of_get ((midRegs P k κ).lawful a) ((hgetR_eq ω').trans hgu')]
      symm; refine Finset.sum_eq_zero fun v _ => ?_
      have h0 : braFO P k κ s (((midRegs P k κ).lens a).set ω' v) ω = 0 := by
        by_contra hn
        have hg := hbra_get _ _ hn
        have hset_get : ((refEnvRegs P.L k κ).lens a).get (((midRegs P k κ).lens a).set ω' v).2 = some v := by
          rw [← hgetR_eq, ((midRegs P k κ).lawful a).get_set, hgetR_eq ω', hgu', Option.map_some]
        rw [hset_get, hgu] at hg; cases hg
      simp [h0]
  | some u =>
    cases hgu' : ((refEnvRegs P.L k κ).lens a).get ω'.2 with
    | none =>
      rw [rect_mul_op_apply_of_get ((psiRegs P k κ).lawful a) ((hgetL_eq ω).trans hgu),
        rect_op_mul_apply_of_get_eq_none ((hgetR_eq ω').trans hgu')]
      refine Finset.sum_eq_zero fun v _ => ?_
      have h0 : braFO P k κ s ω' (((psiRegs P k κ).lens a).set ω v) = 0 := by
        by_contra hn
        have hg := hbra_get _ _ hn
        have hset_get : ((refEnvRegs P.L k κ).lens a).get (((psiRegs P k κ).lens a).set ω v).2 = some v := by
          rw [← hgetL_eq, ((psiRegs P k κ).lawful a).get_set, hgetL_eq ω, hgu, Option.map_some]
        rw [hset_get, hgu'] at hg; cases hg
      simp [h0]
    | some u' =>
      rw [rect_mul_op_apply_of_get ((psiRegs P k κ).lawful a) ((hgetL_eq ω).trans hgu),
        rect_op_mul_apply_of_get ((midRegs P k κ).lawful a) ((hgetR_eq ω').trans hgu')]
      rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single u]
        · rw [hbra_set_eq u' u hgu hgu', mul_comm]
        · intro v _ hv
          have h0 : braFO P k κ s (((midRegs P k κ).lens a).set ω' v) ω = 0 := by
            by_contra hn
            have hg := hbra_get _ _ hn
            have hset_get : ((refEnvRegs P.L k κ).lens a).get (((midRegs P k κ).lens a).set ω' v).2 = some v := by
              rw [← hgetR_eq, ((midRegs P k κ).lawful a).get_set, hgetR_eq ω', hgu', Option.map_some]
            rw [hset_get, hgu] at hg; exact hv (Option.some.inj hg)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro v _ hv
        have h0 : braFO P k κ s ω' (((psiRegs P k κ).lens a).set ω v) = 0 := by
          by_contra hn
          have hg := hbra_get _ _ hn
          have hset_get : ((refEnvRegs P.L k κ).lens a).get (((psiRegs P k κ).lens a).set ω v).2 = some v := by
            rw [← hgetL_eq, ((psiRegs P k κ).lawful a).get_set, hgetL_eq ω, hgu, Option.map_some]
          rw [hset_get, hgu'] at hg; exact hv (Option.some.inj hg.symm)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ u') h

theorem braFO_mul_op1_slotIn_self (s : Fin P.L) (M : CMatrix (TC.Dat k)) :
    braFO P k κ s * (psiRegs P k κ).op1 (Ireg s) M =
      (midRegs P k κ).op1 .out M * braFO P k κ s := by
  ext ω' ω
  have hgetR : ((midRegs P k κ).lens .out).get ω' = some ω'.1.1 := rfl
  rw [show (psiRegs P k κ).op1 (Ireg s) M = ((psiRegs P k κ).lens (Ireg s)).op M from rfl,
    show (midRegs P k κ).op1 .out M = ((midRegs P k κ).lens .out).op M from rfl,
    rect_op_mul_apply_of_get ((midRegs P k κ).lawful .out) hgetR]
  cases hgetL : ((psiRegs P k κ).lens (Ireg s)).get ω with
  | none =>
    rw [rect_mul_op_apply_of_get_eq_none hgetL]
    symm
    refine Finset.sum_eq_zero fun u' _ => ?_
    have hz : braFO P k κ s ((midRegs P k κ).lens .out |>.set ω' u') ω = 0 := by
      simp only [braFO, Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, _, _, _, hlab⟩
      have hsome : ((psiRegs P k κ).lens (Ireg s)).get ω = some u' := by
        rw [psiRegs, TC.Regs.cfg_get_slotIn, hlab]
        cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens,
          midRegs, midOutLens, TC.Lens.fst, TC.Lens.whole]
      rw [hgetL] at hsome; cases hsome
    simp [hz]
  | some u =>
    rw [rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hgetL]
    have hget_raw : (ω.2.2 s).bind (TC.HasData.inField (k := k)).get = some u := by
      simpa [psiRegs, TC.Regs.cfg_get_slotIn] using hgetL
    have hset_get : ∀ v : TC.Dat k, ((psiRegs P k κ).lens (Ireg s)).get
        (((psiRegs P k κ).lens (Ireg s)).set ω v) = some v := fun v => by
      rw [((psiRegs P k κ).lawful (Ireg s)).get_set, hgetL, Option.map_some]
    rw [Finset.sum_eq_single ω'.1.1]
    · rw [Finset.sum_eq_single u]
      · rw [mul_comm]
        congr 1
        simp only [braFO, Matrix.of_apply]
        refine if_congr ?_ rfl rfl
        have hrest : (((psiRegs P k κ).lens (Ireg s)).set ω ω'.1.1).1 = ω.1 ∧
            (((psiRegs P k κ).lens (Ireg s)).set ω ω'.1.1).2.1 = ω.2.1 ∧
            Function.update (((psiRegs P k κ).lens (Ireg s)).set ω ω'.1.1).2.2 s none =
              Function.update ω.2.2 s none := by
          refine ⟨?_, ?_, ?_⟩
          · show ((TC.cfgLens (psiOutLens P k) (refDataLens k) (Ireg s)).set ω ω'.1.1).1 = ω.1
            rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]; rfl
          · show ((TC.cfgLens (psiOutLens P k) (refDataLens k) (Ireg s)).set ω ω'.1.1).2.1 = ω.2.1
            rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]; rfl
          · funext j
            by_cases hjs : j = s
            · subst hjs; simp
            · simp only [Function.update_of_ne hjs]
              show ((TC.cfgLens (psiOutLens P k) (refDataLens k) (Ireg s)).set ω ω'.1.1).2.2 j = ω.2.2 j
              rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]
              simp [TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi, Function.update_of_ne hjs]
        have hmid_set : ((midRegs P k κ).lens .out).set ω' u = ((u, ω'.1.2), ω'.2) := rfl
        rw [hrest.1, hrest.2.1, hrest.2.2, hmid_set]
        have hlab_iff : (((psiRegs P k κ).lens (Ireg s)).set ω ω'.1.1).2.2 s =
              some (slotLab P s (.tagC ω'.1.1 ω.1.1.1)) ↔
            ω.2.2 s = some (slotLab P s (.tagC u ω.1.1.1)) := by
          cases hωs : ω.2.2 s with
          | none => simp [hωs] at hget_raw
          | some l =>
            have hlset : (((psiRegs P k κ).lens (Ireg s)).set ω ω'.1.1).2.2 s =
                some ((TC.HasData.inField (k := k)).set l ω'.1.1) := by
              show ((TC.cfgLens (psiOutLens P k) (refDataLens k) (Ireg s)).set ω ω'.1.1).2.2 s = _
              rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]
              simp [TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi, TC.Lens.option, hωs]
            rw [hlset]
            simp only [Option.some.injEq]
            cases hs : P.pattern s <;> cases l with
            | inl l₁ =>
              cases l₁ <;>
                simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens, hωs] at hget_raw ⊢ <;>
                exact fun _ => hget_raw
            | inr l₂ =>
              cases l₂ <;>
                simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens, hωs] at hget_raw ⊢ <;>
                exact fun _ => hget_raw
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => hlab_iff
      · intro v _ hv
        have hz : braFO P k κ s (((midRegs P k κ).lens .out).set ω' v) ω = 0 := by
          simp only [braFO, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨_, _, _, _, hlab⟩
          have hsome : ((psiRegs P k κ).lens (Ireg s)).get ω = some v := by
            rw [psiRegs, TC.Regs.cfg_get_slotIn, hlab]
            cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum,
              LC.Lab1.inLens, midRegs, midOutLens, TC.Lens.fst, TC.Lens.whole]
          rw [hgetL] at hsome; exact absurd (Option.some.inj hsome).symm hv
        simp [hz]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro v _ hv
      have hz : braFO P k κ s ω' (((psiRegs P k κ).lens (Ireg s)).set ω v) = 0 := by
        simp only [braFO, Matrix.of_apply, ite_eq_right_iff]
        rintro ⟨_, _, _, _, hlab⟩
        have hsome : ((psiRegs P k κ).lens (Ireg s)).get
            (((psiRegs P k κ).lens (Ireg s)).set ω v) = some ω'.1.1 := by
          change ((((psiRegs P k κ).lens (Ireg s)).set ω v).2.2 s).bind
            (TC.HasData.inField (k := k)).get = some ω'.1.1
          rw [hlab]
          cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum,
            LC.Lab1.inLens]
        rw [hset_get v] at hsome; exact absurd (Option.some.inj hsome) hv
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ ω'.1.1) h

private theorem braFO_mul_Lt_of_ne {s j : Fin P.L} (hj : j ≠ s) :
    braFO P k κ s * Lt P k κ j = LtMid P k κ j * braFO P k κ s := by
  simp only [Lt, LtMid, weightL]
  have hbell : braFO P k κ s * (psiRegs P k κ).bellAt .ref (Ireg j) =
      (midRegs P k κ).bellAt .ref (Ireg j) * braFO P k κ s := by
    rw [LAppWeightsDefAux.bellAt_eq_sum_single (psiRegs P k κ) (by intro h; cases h),
      LAppWeightsDefAux.bellAt_eq_sum_single (midRegs P k κ) (by intro h; cases h),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_assoc,
      braFO_mul_op1_of_ne P (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
      Matrix.mul_assoc,
      braFO_mul_op1_of_ne P (by intro h; cases h) (fun h => hj (by cases h; rfl)) (by intro h; cases h),
      ← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, braFO_mul_tagPProj_of_ne P hj, Matrix.mul_assoc, hbell, ← Matrix.mul_assoc]

theorem braFO_mul_Kt (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) {s : Fin P.L} (hs : s ∉ slotSet P π)
    (t : Fin P.L) :
    braFO P k κ s * Kt P k κ π θ t = KtMid P k κ π θ t * braFO P k κ s := by
  have hsum : braFO P k κ s * (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), Lt P k κ j) =
      (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), LtMid P k κ j) * braFO P k κ s := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sum,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    exact braFO_mul_Lt_of_ne P fun h => hs (h ▸ (Finset.mem_filter.mp hj).1)
  have hA : IsUnit (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), Lt P k κ j).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ =>
        weightL_posSemidef _ _ (tagPProj_isHermitian P) (tagPProj_mul_self P)
          (tagPProj_commute_op1 P) j) hθ).isUnit
  have hB : IsUnit (1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t), LtMid P k κ j).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ =>
        weightL_posSemidef _ _ (midTagProjData P k κ).tagP_isHermitian
          (midTagProjData P k κ).tagP_mul_self (midTagProjData P k κ).tagP_commute_op1 j) hθ).isUnit
  exact LAppWeightsDefAux.inv_eq_of_intertwine hA hB hsum

theorem braFO_mul_Bt (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k))
    {s : Fin P.L} (hs : s ∉ slotSet P π) (t : Fin P.L) :
    braFO P k κ s * Bt P k κ π θ D₀ t = BtMid P k κ π θ D₀ t * braFO P k κ s := by
  have hD : braFO P k κ s * (psiRegs P k κ).op1 .ref D₀ =
      (midRegs P k κ).op1 .ref D₀ * braFO P k κ s :=
    braFO_mul_op1_of_ne P (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) D₀
  have hDh : braFO P k κ s * ((psiRegs P k κ).op1 .ref D₀)ᴴ =
      ((midRegs P k κ).op1 .ref D₀)ᴴ * braFO P k κ s := by
    rw [(psiRegs P k κ).op1_conjTranspose, (midRegs P k κ).op1_conjTranspose]
    exact braFO_mul_op1_of_ne P (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) D₀ᴴ
  by_cases hst : s = t
  · subst hst
    have h0 : braFO P k κ s * tagPProj P k κ s = 0 := by
      ext ω' ω
      rw [tagPProj, Matrix.mul_diagonal, Matrix.zero_apply]
      by_cases h : braFO P k κ s ω' ω = 0
      · simp [h]
      · have hp : ω'.1.2 = (ω.1.1.2, ω.1.2) ∧ ω'.2.1 = ω.2.1 ∧ ω'.2.2 s = none ∧
            Function.update ω.2.2 s none = ω'.2.2 ∧
            ω.2.2 s = some (slotLab P s (.tagC ω'.1.1 ω.1.1.1)) := by
          by_contra hnp; exact h (by simp [braFO, hnp])
        rcases hp with ⟨_, _, _, _, hlab⟩
        have hnot : isSlotTagP P s (ω.2.2 s) = false := by
          cases hs' : isSlotTagP P s (ω.2.2 s)
          · rfl
          · exact absurd ⟨hs', (isSlotTagC_eq_true_iff P s _).mpr ⟨_, _, hlab⟩⟩
              (not_isSlotTagP_and_isSlotTagC P s _)
        simp [hnot]
    have h0' : tagPProjMid P k κ s * braFO P k κ s = 0 := by
      ext ω' ω
      have hdiag : tagPProjMid P k κ s =
          Matrix.diagonal fun ω₁ : MidCfg P k κ => if isSlotTagP P s (ω₁.2.2 s) then 1 else 0 := by
        ext ω₁ ω₂
        by_cases heq : ω₁ = ω₂
        · subst heq; simp [tagPProjMid, tagPProjEnv]
        · by_cases h1 : ω₁.1 = ω₂.1
          · have h2 : ω₁.2 ≠ ω₂.2 := fun h2 => heq (Prod.ext h1 h2)
            simp [tagPProjMid, tagPProjEnv, heq, h2]
          · simp [tagPProjMid, tagPProjEnv, heq, h1]
      rw [hdiag, Matrix.diagonal_mul, Matrix.zero_apply]
      by_cases h : braFO P k κ s ω' ω = 0
      · simp [h]
      · have hp : ω'.1.2 = (ω.1.1.2, ω.1.2) ∧ ω'.2.1 = ω.2.1 ∧ ω'.2.2 s = none ∧
            Function.update ω.2.2 s none = ω'.2.2 ∧
            ω.2.2 s = some (slotLab P s (.tagC ω'.1.1 ω.1.1.1)) := by
          by_contra hnp; exact h (by simp [braFO, hnp])
        rcases hp with ⟨_, _, hnone, _, _⟩
        have hnot : isSlotTagP P s (ω'.2.2 s) = false := by
          rw [hnone]; cases hs' : P.pattern s <;> simp [isSlotTagP, hs']
        simp [hnot]
    have hL : braFO P k κ s * Bt P k κ π θ D₀ s = 0 := by
      have hcP : tagPProj P k κ s * weightB (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ D₀ s =
          weightB (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ D₀ s :=
        tagP_mul_weightB (psiRegs P k κ) (slotSet P π) (psiTagProjData P k κ) θ D₀ s
      change braFO P k κ s * weightB (psiRegs P k κ) (tagPProj P k κ) (slotSet P π) θ D₀ s = 0
      rw [← hcP, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
    have hR : BtMid P k κ π θ D₀ s * braFO P k κ s = 0 := by
      have hcP : tagPProjMid P k κ s * weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ s =
          weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ s :=
        tagP_mul_weightB (midRegs P k κ) (slotSet P π) (midTagProjData P k κ) θ D₀ s
      have hH := weightB_isHermitian (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π)
        (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
        (midTagProjData P k κ).tagP_commute_op1 hθ D₀ s
      have hPr : weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ s *
          tagPProjMid P k κ s =
          weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ s := by
        have := congrArg Matrix.conjTranspose hcP
        have hPH : (tagPProjMid P k κ s)ᴴ = tagPProjMid P k κ s :=
          ((midTagProjData P k κ).tagP_isHermitian s).eq
        rw [Matrix.conjTranspose_mul, hH.eq, hPH] at this
        exact this
      change weightB (midRegs P k κ) (tagPProjMid P k κ) (slotSet P π) θ D₀ s * braFO P k κ s = 0
      rw [← hPr, Matrix.mul_assoc, h0', Matrix.mul_zero]
    exact hL.trans hR.symm
  · have hK := braFO_mul_Kt (k := k) (κ := κ) P π hθ hs t
    have hL := braFO_mul_Lt_of_ne (k := k) (κ := κ) P (s := s) (j := t) (Ne.symm hst)
    calc braFO P k κ s * Bt P k κ π θ D₀ t
        = braFO P k κ s * ((psiRegs P k κ).op1 .ref D₀)ᴴ * Kt P k κ π θ t * Lt P k κ t *
            Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ := by
          simp only [Bt, weightB, Kt, Lt, Matrix.mul_assoc]
      _ = ((midRegs P k κ).op1 .ref D₀)ᴴ * (braFO P k κ s * Kt P k κ π θ t) * Lt P k κ t *
            Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ := by
          rw [hDh]; simp only [Matrix.mul_assoc]
      _ = ((midRegs P k κ).op1 .ref D₀)ᴴ * KtMid P k κ π θ t * (braFO P k κ s * Lt P k κ t) *
            Kt P k κ π θ t * (psiRegs P k κ).op1 .ref D₀ := by
          rw [hK]; simp only [Matrix.mul_assoc]
      _ = ((midRegs P k κ).op1 .ref D₀)ᴴ * KtMid P k κ π θ t * LtMid P k κ t *
            (braFO P k κ s * Kt P k κ π θ t) * (psiRegs P k κ).op1 .ref D₀ := by
          rw [hL]; simp only [Matrix.mul_assoc]
      _ = ((midRegs P k κ).op1 .ref D₀)ᴴ * KtMid P k κ π θ t * LtMid P k κ t *
            KtMid P k κ π θ t * (braFO P k κ s * (psiRegs P k κ).op1 .ref D₀) := by
          rw [hK]; simp only [Matrix.mul_assoc]
      _ = BtMid P k κ π θ D₀ t * braFO P k κ s := by
          rw [hD]; simp only [BtMid, weightB, KtMid, LtMid, Matrix.mul_assoc]

theorem braFO_mul_Rs (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (s : Fin P.L) :
    braFO P k κ s * Rs P k κ π lam s = RsMid P k κ π lam s * braFO P k κ s := by
  have hsum : braFO P k κ s *
        (1 + (lam : ℂ) • retSumAt (psiRegs P k κ) (tagCProj P k κ) (slotSet P (!π)) (Ireg s) s) =
      (1 + (lam : ℂ) • retSumAt (midRegs P k κ) (tagCProjMid P k κ) (slotSet P (!π)) .out s) *
        braFO P k κ s := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, retSumAt, Matrix.mul_sum,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, retSumAt, Matrix.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp hi).2
    have hbell : braFO P k κ s * (psiRegs P k κ).bellAt (Ireg s) (.slotIn i) =
        (midRegs P k κ).bellAt .out (.slotIn i) * braFO P k κ s := by
      rw [LAppWeightsDefAux.bellAt_eq_sum_single (psiRegs P k κ)
          (fun h => his (TC.Addr.slotIn.inj h).symm),
        LAppWeightsDefAux.bellAt_eq_sum_single (midRegs P k κ) (by intro h; cases h),
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Matrix.mul_assoc, braFO_mul_op1_slotIn_self P s, Matrix.mul_assoc,
        braFO_mul_op1_of_ne P (by intro h; cases h) (fun h => his (by cases h; rfl))
          (by intro h; cases h), ← Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, braFO_mul_tagCProj_of_ne P his, Matrix.mul_assoc, hbell,
      ← Matrix.mul_assoc]
  have hA : IsUnit (1 + (lam : ℂ) •
      retSumAt (psiRegs P k κ) (tagCProj P k κ) (slotSet P (!π)) (Ireg s) s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (retSumAt_posSemidef (psiRegs P k κ) (slotSet P (!π))
        (psiTagProjData P k κ) (Ireg s) s
        (fun i hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)) hlam).isUnit
  have hB : IsUnit (1 + (lam : ℂ) •
      retSumAt (midRegs P k κ) (tagCProjMid P k κ) (slotSet P (!π)) .out s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (retSumAt_posSemidef (midRegs P k κ) (slotSet P (!π))
        (midTagProjData P k κ) .out s (fun _ _ h => by cases h)) hlam).isUnit
  have hK := LAppWeightsDefAux.inv_eq_of_intertwine hA hB hsum
  have hQ0 : braFO P k κ s * (1 - (psiRegs P k κ).op1 (Ireg s) 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, braFO_mul_op1_slotIn_self P s 1,
      show (midRegs P k κ).op1 .out 1 = 1 by
        rw [midRegs, TC.Regs.cfg_op1_out, midOutLens,
          show (TC.Lens.whole (V := TC.Dat k)).fst.op 1 = 1 by
            ext ⟨a, b⟩ ⟨a', b'⟩
            simp only [TC.Lens.op_apply, TC.Lens.fst, TC.Lens.whole, TC.Lens.link,
              Matrix.one_apply, Prod.mk.injEq]
            by_cases hb : b = b' <;> by_cases ha : a = a' <;> simp [hb, ha]]
        exact Matrix.one_kronecker_one,
      Matrix.one_mul, sub_self]
  have hQ0' : (1 - (midRegs P k κ).op1 .out 1) * braFO P k κ s = 0 := by
    rw [show (midRegs P k κ).op1 .out 1 = 1 by
        rw [midRegs, TC.Regs.cfg_op1_out, midOutLens,
          show (TC.Lens.whole (V := TC.Dat k)).fst.op 1 = 1 by
            ext ⟨a, b⟩ ⟨a', b'⟩
            simp only [TC.Lens.op_apply, TC.Lens.fst, TC.Lens.whole, TC.Lens.link,
              Matrix.one_apply, Prod.mk.injEq]
            by_cases hb : b = b' <;> by_cases ha : a = a' <;> simp [hb, ha]]
        exact Matrix.one_kronecker_one,
      sub_self, Matrix.zero_mul]
  change braFO P k κ s * (psiRegs P k κ).ptAt (Ireg s) _ =
    (midRegs P k κ).ptAt .out _ * braFO P k κ s
  rw [(psiRegs P k κ).ptAt_apply, (midRegs P k κ).ptAt_apply,
    Matrix.mul_add, Matrix.add_mul,
    show braFO P k κ s * ((1 - (psiRegs P k κ).op1 (Ireg s) 1) * _ *
          (1 - (psiRegs P k κ).op1 (Ireg s) 1)) = 0 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ0, Matrix.zero_mul, Matrix.zero_mul],
    show (1 - (midRegs P k κ).op1 .out 1) * _ *
          (1 - (midRegs P k κ).op1 .out 1) * braFO P k κ s = 0 by
      rw [Matrix.mul_assoc _ _ (braFO P k κ s), hQ0', Matrix.mul_zero],
    add_zero, add_zero, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, braFO_mul_op1_slotIn_self P s,
    Matrix.mul_assoc _ (braFO P k κ s),
    show braFO P k κ s * bellResolventAt (psiRegs P k κ) (tagCProj P k κ) (slotSet P !π) (Ireg s) s lam =
      bellResolventAt (midRegs P k κ) (tagCProjMid P k κ) (slotSet P !π) .out s lam * braFO P k κ s from hK,
    ← Matrix.mul_assoc ((midRegs P k κ).op1 .out _) _ (braFO P k κ s),
    Matrix.mul_assoc _ (braFO P k κ s) ((psiRegs P k κ).op1 (Ireg s) _),
    braFO_mul_op1_slotIn_self P s]
  simp only [Matrix.mul_assoc]

end MidWeights

end

end Indefinite.LApp
