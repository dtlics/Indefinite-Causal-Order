import Indefinite.LAppNormLowA

/-!
# Low-range operator norm bound: `B_H`, `O_t → Y` replacement, and `[L23]` (`LAppNormLow`)

Tier C module `LAppNormLow` (row `LAppNormLow` of Tier C outline Part 5.7, Lemma 9 chain).
The auxiliary-`Y` operators `WsAux`, `AsAux`, `LHAux`, `LHAuxLt`, their Loewner/`av_Y`/commutation
properties, `LH_norm_le`, the reindexing `toRefY`, `toRefY_pauli_mul_WsAux_centered`, and the
`i = s` `rowsign` helper `sum_normSq_Bt_sum_WsAux_le` are in `LAppNormLowA`, imported and
re-exported here; consumers (`LAppDerivLow`, `LAppLemma9`) import this file only.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:derivlow` (lines 242–265):
* `B_H = N⁻¹ ∑_{s < t} Hᵀ_{O_s} B_t (E_{st} - av_{O_t} E_{st})`, decomposed by outward slot `t` as
  `B_H = ∑_t B_{H t}`;
* orthogonality over `t` (fresh `O_t` centers), replacing `O_t` by the auxiliary `Y` register in
  each square (`BHtSet_apply_eq_auxY`, `normSq_liftRun_BHtSet_eq_auxY`), and the prefix inequality
  `eq:prefix` (`LC.prefix_ineq`) give
  `N² ‖B_H v‖₂² = ∑_t ‖B_t L_H(t) v(t)‖₂² ≤ ∑_t ‖B_t L_H v‖₂² ≤ ‖∑_t B_t²‖ C_λ ≤ C_λ' y`;
* the same bound holds on prefixes (`norm_test_prefix`, used in `LAppDerivLow` case `i > t`);
* summing over the `N - 1` traceless Paulis `H ≠ 0` proves `‖M w‖₂ ≤ √(C_λ' y)` (`norm_M_le`).

**Plan.**  Tier C outline Part 5.7 (row `LAppNormLow`: imports `LAppWeightsDef`,
`LCHistory`, `LAppLoewner`; consumers `LAppDerivLow`, `LAppLemma9`), Part 3.2 (split rule);
lower-bound appendix outline `[L23]` and §5.3 entry `LAppNormLow` (`BH`, `LH_norm_le`, `norm_test`,
`norm_M_le`).

## Contents

* **Test coefficients (`BHtSet`, `BHt`, `BH`):**
  * `BHtSet π θ lam D₀ E₀ H S t` (summing over `s ∈ S.filter (· < t)`, for `LAppDerivLow` case
    splits), `BHt = BHtSet … (slotSet P (!π))`, `BH = ∑_t BHt … t`.
  * Coefficient obligations for `TCInterfaces.LowTest2` (`LAppLemma9`): `BHtSet_eq_zero_of_notMem`,
    `BHt_eq_zero_of_notMem`, `BHt_eq_zero_of_retBox`, `BHtSet_eq_BtEnv_mul`,
    `tagPProjEnv_mul_BHtSet`, `BHtSet_mul_tagPProjEnv`, `BHtSet_isHermitian`, `BHt_isHermitian`,
    `BHtSet_suppLE`, `BHt_suppLE`, `BHtSet_centered`, `BHt_centered`, `BHtSet_indepH'`,
    `BHt_indepH'`, `BHtSet_comm_BtEnv`, `BHt_comm_BtEnv`, `continuous_BHtSet`, `continuous_BHt`.
* **Auxiliary-`Y` embedding and `O_t → Y` replacement:**
  * `embedY`, `embedYOut` (embedding `LowOmega` / `LowOmegaOut` into `LC.Omega` / `LC.OmegaOut`
    with enlarged reference `R' = Dat k × Ref k`), with `embedY_history`, `embedYOut_final`,
    `embedY_blankFrom`, `liftRun_toRefY_one_kron_embedY`, `lift_toRefY_one_kron_embedYOut`,
    `sum_normSq_embedY`, `sum_normSq_embedYOut`.
  * `BHtSet_apply_eq_auxY` (entrywise `O_t → Y` identification).
  * `normSq_liftRun_BHtSet_eq_auxY` (exact equality replacing `O_t` by `Y` in the squared norm
    after `slotOp t` fires on a vector blank at `t`, for any `S ⊆ (slotSet P (!π)).filter (· < t)`).
* **Main bounds (`[L23]`):**
  * `BHt_orthogonal` (distinct outward slots `t₁ ≠ t₂` are orthogonal for local runs without
    insertions at `j ≥ max t₁ t₂`).
  * **`norm_test_prefix`**: `N² ‖(∑_{t < τ} BHt H t) v(τ)‖₂² ≤ ((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²`.
  * **`norm_test`**: `N² ‖BH H v‖₂² ≤ ((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²` (and `norm_test_low`).
  * **`norm_M_le`**: `‖∑_{H ≠ 0} (K_H ⊗ 1) BH_H (C ⊗ 1)ᴴ v‖₂ ≤ √(((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²)`
    for any contractions `K_H` and unitary `C` on `Fin 2 × Fin D` (and `norm_M_le_low`).

## Conventions

* `BHt` is defined for all `H : LC.PIdx k`; `norm_test_prefix`, `norm_test`, `norm_test_low`
  require `H ≠ 0` (so `Hᵀ_{O_s} W_s` is centered for `LC.prefix_ineq`).
* `BHt_eq_zero_of_retBox` writes `P.pattern t = !π` (definitionally `LC.retBox π`, since this
  module does not import `LCBackward`), and `BHtSet_indepH'`/`BHt_indepH'` write the `LC.IndepH'`
  equation inline for the same reason.
* `BHt` is NOT named `Mlow` in `norm_M_le`, avoiding any clash with `LAppMeanLow.Mlow`; `norm_M_le`
  applies directly to `TCInterfaces.LowTest2.Mtest` (with `K H = lowGen` and `C = lowCorr`).
* All constants are explicit in `θ, λ`; `*_low` specializes to `θ = outTheta LP π`, `lam = cs.lam`
  and `‖ψ‖₂² ≤ 1`, giving `32 / cs.lam ^ 3 * outLen LP π`.

## Proof routes

* `BHtSet_eq_BtEnv_mul`: `weightB_commute_op1` and `Finset.mul_sum`.
* `BHtSet_isHermitian`: for each `s ∈ S.filter (· < t)`, the three factors
  `op1 (Oreg s) (pauli H)ᵀ`, `BtEnv t`, and `EstEnv s t - av_{O_t} EstEnv s t` are Hermitian
  (`pauli_transpose_isHermitian`, `BtEnv_posSemidef`, `EstEnv_posSemidef`, `avAt_posSemidef`) and
  pairwise commute (`weightB_commute_op1`, `BtEnv_commute_EstEnv`, `BtEnv_commute_avOut_EstEnv`,
  and disjoint addresses/tags since `s < t`).
* `BHtSet_suppLE`: combine `BtEnv_suppLE`, `EstEnv_suppLE`, `avOut_EstEnv_suppLE`, and
  `op1 (Oreg s)` (`s < t`) using `LC.SuppLT.mul`/`sum`/`smul`/`sub`.
* `BHtSet_centered`: `op1 (Oreg s) (pauli H)ᵀ * BtEnv t` commutes with every `op1 (Oreg t) A`
  (`s ≠ t` and `BtEnv` uses only `.ref`, `Ireg j`, `tagP j`), so `avAt (Oreg t)` pulls it out;
  `avAt (Oreg t) (EstEnv s t - avAt (Oreg t) (EstEnv s t)) = 0` by `avAt_avAt`; conclude with
  `slotOp_conjTranspose_mul_centered` and `tagPProjEnv_mul_EstEnv` / `tagPProjEnv_mul_op1_slotOut_one`.
* `BHtSet_indepH'`: `refEnvRegs` only accesses `r.2.1` and `tagPProjEnv`/`tagCProjEnv` only access
  `env`; use `commute_nonsing_inv` for the inverses inside `KtEnv`/`RsEnv`, so every matrix
  commutes with the `h'`-coordinate projectors/swaps.
* `continuous_BHtSet`: `BtEnv` and `EstEnv` are quadratic in `D₀, E₀` and `avAt` is linear.
* `BHtSet_apply_eq_auxY`: expand `BHtSet_eq_BtEnv_mul` and note that `BtEnv t`,
  `op1 (Oreg s) (pauli H)ᵀ`, and `RsEnv s` leave `Oreg t` untouched (since `s < t`), while on
  `P`-tagged `t`, `EstEnv s t` and `avAt (Oreg t) (EstEnv s t)` match `DsAux s` and
  `avAt .out (DsAux s)` with `O_t` mapped to `.out`.
* `embedY_history`, `embedYOut_final`: induction on `t` using `slotOp_apply`, `midOp`, `postOp`
  (all act as the identity on the reference register `R'`).
* `normSq_liftRun_BHtSet_eq_auxY`: expand `slotOp t *ᵥ x` via `LC.kraus_box1_tagP` (amplitude
  `α = √(1-η) √r n^{-1/2}`, independent of `v`), apply `BHtSet_apply_eq_auxY`, and notice that
  on the RHS the sum over the output data `v_sys` produces a factor `n = 2^k` canceling `(2^k)⁻¹`.
* `BHt_orthogonal`: `t₁ < t₂` uses `LC.test_last` at `t₂` with `CenteredTest.mul_left`
  (`SuppLE t₁ (BHt t₁)ᴴ` implies `SuppLT t₂`); `t₂ < t₁` conjugates and swaps `t₁, t₂`.
* `norm_test_prefix`: use `LC.cancel_backwards_final` to pass to `LC.final`, `BHt_orthogonal` to
  split into a sum over `t < τ` with `t ∈ slotSet P π`, `LC.cancel_backwards_final` again to return
  to time `t + 1`, `midOp_isometry` + `midOp_mul_liftRun`, `normSq_liftRun_BHtSet_eq_auxY`,
  `LC.prefix_ineq` (with `R' = Dat k × Ref k`, `toRefY_one_kron_BtEnv_suppLE`,
  `toRefY_pauli_mul_WsAux_centered` and `LHAuxLt_succ`), `sum_BtEnv_sq_le`, `LH_norm_le`, and
  `sum_normSq_embedYOut` + `LC.final_norm`.
* `norm_test`: apply `norm_test_prefix` at `τ = P.L` with `postOp_isometry` and `postOp_mul_liftRun`.
* `norm_M_le`: Minkowski's inequality over `H : {H : LC.PIdx k // H ≠ 0}` (card `4^k - 1 ≤ 4^k`),
  `‖outRefOp (K H ⊗ₖ 1)‖ ≤ ‖K H‖ ≤ 1`, commutation of `outRefOp (Cᴴ ⊗ₖ 1)` with `lift (BH H)`,
  unitarity of `outRefOp (Cᴴ ⊗ₖ 1)`, and `norm_test`.

Private helpers go in the namespace `Indefinite.LApp.LAppNormLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Test coefficients `B_{Ht}` and `B_H` (`weights.tex` line 246) -/

section BHDefs

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Slot-`t` coefficient restricted to return slots `s ∈ S.filter (· < t)` (for `LAppDerivLow`
case splits):
`N⁻¹ ∑_{s ∈ S, s < t} Hᵀ_{O_s} B_t (E_{st} - av_{O_t} E_{st})` if `t ∈ slotSet P π`, else `0`. -/
def BHtSet (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    (S : Finset (Fin P.L)) (t : Fin P.L) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  if t ∈ slotSet P π then
    (4 ^ k : ℂ)⁻¹ • ∑ s ∈ S.filter (· < t),
      (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
        BtEnv P k κ π θ D₀ t *
        (EstEnv P k κ π lam E₀ s t -
          (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))
  else 0

variable (k κ) in
/-- Slot-`t` test coefficient `B_{H t}` on `Ref k × LowEnv P k κ`. -/
def BHt (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (t : Fin P.L) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  BHtSet P k κ π θ lam D₀ E₀ H (slotSet P (!π)) t

variable (k κ) in
/-- **Plan `BH`** (`weights.tex` line 246):
`B_H = ∑_t B_{H t} = N⁻¹ ∑_{s < t} Hᵀ_{O_s} B_t (E_{st} - av_{O_t} E_{st})`. -/
def BH (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  ∑ t : Fin P.L, BHt P k κ π θ lam D₀ E₀ H t

theorem BHtSet_eq_zero_of_notMem (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) (S : Finset (Fin P.L)) {t : Fin P.L} (ht : t ∉ slotSet P π) :
    BHtSet P k κ π θ lam D₀ E₀ H S t = 0 := by
  simp [BHtSet, ht]

theorem BHt_eq_zero_of_notMem (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {t : Fin P.L} (ht : t ∉ slotSet P π) :
    BHt P k κ π θ lam D₀ E₀ H t = 0 :=
  BHtSet_eq_zero_of_notMem P π θ lam D₀ E₀ H _ ht

/-- **`outOnly` obligation for `TCInterfaces.LowTest2`** (`!π` is definitionally `LC.retBox π`). -/
theorem BHt_eq_zero_of_retBox (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {t : Fin P.L} (ht : P.pattern t = !π) :
    BHt P k κ π θ lam D₀ E₀ H t = 0 :=
  BHt_eq_zero_of_notMem P π θ lam D₀ E₀ H (by simp [ht])

theorem BHtSet_eq_BtEnv_mul (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) (S : Finset (Fin P.L)) {t : Fin P.L} (ht : t ∈ slotSet P π) :
    BHtSet P k κ π θ lam D₀ E₀ H S t =
      (4 ^ k : ℂ)⁻¹ • (BtEnv P k κ π θ D₀ t *
        ∑ s ∈ S.filter (· < t),
          (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
            (EstEnv P k κ π lam E₀ s t -
              (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))) := by
  rw [BHtSet, if_pos ht, Finset.mul_sum]
  refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Matrix.mul_assoc]
  have hc : Commute (BtEnv P k κ π θ D₀ t) ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) :=
    weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
      (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg s).symm
      (fun j _ => (Ireg_ne_Oreg j s).symm) (Ireg_ne_Oreg t s).symm (LC.pauli H)ᵀ
  exact congrArg (· * _) hc.symm.eq

theorem tagPProjEnv_mul_BHtSet (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) (S : Finset (Fin P.L)) (t : Fin P.L) :
    tagPProjEnv P k κ t * BHtSet P k κ π θ lam D₀ E₀ H S t =
      BHtSet P k κ π θ lam D₀ E₀ H S t := by
  by_cases ht : t ∈ slotSet P π
  · rw [BHtSet_eq_BtEnv_mul P π θ lam D₀ E₀ H S ht, Matrix.mul_smul, ← Matrix.mul_assoc,
      tagPProjEnv_mul_BtEnv]
  · simp [BHtSet, ht]

namespace LAppNormLowAux

private theorem bellAt_eq_sum_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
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
    by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2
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

private theorem commute_bellAt_of_commute_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) {X : CMatrix Ω}
    (ha : ∀ A, Commute X (ℛ.op1 a A)) (hb : ∀ A, Commute X (ℛ.op1 b A)) :
    Commute X (ℛ.bellAt a b) := by
  rw [bellAt_eq_sum_single ℛ hab]
  exact (Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ =>
    (ha _).mul_right (hb _)).smul_right _

private theorem EstEnv_commute_op1_slotOut_of_ne (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    {s t s' : Fin P.L} (hst : s' ≠ t) (A : CMatrix (TC.Dat k)) :
    Commute (EstEnv P k κ π lam E₀ s t) ((refEnvRegs P.L k κ).op1 (Oreg s') A) := by
  let ℛ := refEnvRegs P.L k κ
  let hT := refEnvTagProjData P k κ
  have hO_Ot : ∀ B, Commute (ℛ.op1 (Oreg s') A) (ℛ.op1 (Oreg t) B) := fun B =>
    ℛ.op1_commute (fun h => hst (Oreg_injective h)) A B
  have hO_Oth : Commute (ℛ.op1 (Oreg s') A) (ℛ.op1 (Oreg t) E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hO_Ot E₀ᴴ
  have hO_R : Commute (ℛ.op1 (Oreg s') A) (RsEnv P k κ π lam s) :=
    (weightRAt_commute_op1 ℛ (slotSet P (!π)) hT (Ireg s) s lam
      (Ireg_ne_Oreg s s').symm
      (fun i _ => (Ireg_ne_Oreg i s').symm) A).symm
  have hO_P : Commute (ℛ.op1 (Oreg s') A) (PstEnv P k κ s t) :=
    (((hT.tagC_commute_op1 s (Oreg s') A).symm).mul_right
      ((hT.tagP_commute_op1 t (Oreg s') A).symm)).mul_right
      (commute_bellAt_of_commute_pair ℛ (Ireg_ne_Oreg s t)
        (fun B => ℛ.op1_commute (Ireg_ne_Oreg s s').symm A B) hO_Ot)
  exact ((((hO_Oth.mul_right hO_R).mul_right hO_P).mul_right hO_R).mul_right (hO_Ot E₀)).symm

private theorem avOut_EstEnv_commute_op1_slotOut_of_ne (π : Bool) (lam : ℝ)
    (E₀ : CMatrix (TC.Dat k)) {s t s' : Fin P.L} (hst : s' ≠ t) (A : CMatrix (TC.Dat k)) :
    Commute ((refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))
      ((refEnvRegs P.L k κ).op1 (Oreg s') A) := by
  let ℛ := refEnvRegs P.L k κ
  have hO_Ot : ∀ B, Commute (ℛ.op1 (Oreg s') A) (ℛ.op1 (Oreg t) B) := fun B =>
    ℛ.op1_commute (fun h => hst (Oreg_injective h)) A B
  have hc := EstEnv_commute_op1_slotOut_of_ne P (k := k) (κ := κ) π lam E₀ (s := s) hst A
  change ℛ.avAt (Oreg t) _ * _ = _ * ℛ.avAt (Oreg t) _
  rw [← ℛ.avAt_mul_right hO_Ot, ← ℛ.avAt_mul_left hO_Ot, hc.eq]

private theorem tagPProjEnv_commute_EstEnv (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) :
    Commute (tagPProjEnv P k κ t) (EstEnv P k κ π lam E₀ s t) := by
  let ℛ := refEnvRegs P.L k κ
  let hT := refEnvTagProjData P k κ
  have hcO : ∀ B, Commute (tagPProjEnv P k κ t) (ℛ.op1 (Oreg t) B) :=
    hT.tagP_commute_op1 t (Oreg t)
  have hcOh : Commute (tagPProjEnv P k κ t) (ℛ.op1 (Oreg t) E₀)ᴴ := by
    rw [ℛ.op1_conjTranspose]; exact hcO E₀ᴴ
  have hcR : Commute (tagPProjEnv P k κ t) (RsEnv P k κ π lam s) :=
    weightRAt_commute_of_commute ℛ (slotSet P (!π)) hT (Ireg s) s lam
      (hT.tagP_commute_tagC t) (hT.tagP_commute_op1 t)
  have hcP : Commute (tagPProjEnv P k κ t) (PstEnv P k κ s t) :=
    ((hT.tagP_commute_tagC t s).mul_right (Commute.refl _)).mul_right
      (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t) (Ireg_ne_Oreg s t))
  exact (((hcOh.mul_right hcR).mul_right hcP).mul_right hcR).mul_right (hcO E₀)

private theorem op1_slotOut_suppLT {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ)
    (A : CMatrix (TC.Dat k)) :
    LC.SuppLT τ ((refEnvRegs P.L k κ).op1 (Oreg s) A) := by
  intro r₁ r₂ e₁ e₂
  rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply]
  have hcs : ∀ e : LowEnv P k κ, LC.cutEnv τ e s = e s := fun e => if_pos hs
  by_cases h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h]
    have hlink : (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e₁ e₂ =
        (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link
          (LC.cutEnv τ e₁) (LC.cutEnv τ e₂) := by
      simp only [TC.slotOutLens, TC.Lens.link, TC.Lens.pi, hcs]
      cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₁ s) <;>
        cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₂ s) <;>
        try rfl
      rename_i u v
      simp only [Option.map_some]
      refine if_congr ?_ rfl rfl
      constructor
      · intro he; funext j
        by_cases hjs : j = s
        · subst hjs; simpa [hcs] using congrFun he j
        · simp only [Function.update_of_ne hjs, LC.cutEnv_apply]
          split_ifs
          · simpa [Function.update_of_ne hjs] using congrFun he j
          · rfl
      · intro he; funext j
        by_cases hjs : j = s
        · subst hjs; simpa [hcs] using congrFun he j
        · simp only [Function.update_of_ne hjs]
          by_cases hj : (j : ℕ) < τ
          · have := congrFun he j; rw [Function.update_of_ne hjs] at this
            simpa [LC.cutEnv_apply, hj] using this
          · exact h j (not_lt.mp hj)
    rw [hlink]
  · rw [if_neg h]
    have hlink : (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e₁ e₂ = none := by
      simp only [TC.slotOutLens, TC.Lens.link, TC.Lens.pi]
      cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₁ s) <;>
        cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₂ s) <;>
        try rfl
      simp only [Option.bind_some]
      refine if_neg fun he => h fun j hj => ?_
      have hjs : j ≠ s := fun h' => by subst h'; omega
      simpa [Function.update_of_ne hjs] using congrFun he j
    rw [hlink]; simp

private def refH'Equiv (k : ℕ) (κ : Type) :
    LC.Ref k × LowEnv P k κ ≃ Fin 2 × ((Fin 2 × TC.Dat k) × LowEnv P k κ) where
  toFun q := (q.1.2.2, ((q.1.1, q.1.2.1), q.2))
  invFun q := ((q.2.1.1, q.2.1.2, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def liftH' (M₀ : CMatrix ((Fin 2 × TC.Dat k) × LowEnv P k κ)) :
    CMatrix (LC.Ref k × LowEnv P k κ) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ M₀).submatrix (refH'Equiv P k κ) (refH'Equiv P k κ)

omit [Fintype κ] [DecidableEq κ] in
private theorem liftH'_apply (M₀ : CMatrix ((Fin 2 × TC.Dat k) × LowEnv P k κ))
    (c c' : Fin 2) (u u' : TC.Dat k) (h h' : Fin 2) (e e' : LowEnv P k κ) :
    liftH' P M₀ ((c, u, h), e) ((c', u', h'), e') =
      if h = h' then M₀ ((c, u), e) ((c', u'), e') else 0 := by
  simp [liftH', refH'Equiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [Fintype κ] in
private theorem mem_range_liftH'_one :
    (1 : CMatrix (LC.Ref k × LowEnv P k κ)) ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  refine ⟨1, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  rw [liftH'_apply]
  by_cases hh : h = h' <;> simp [hh, Matrix.one_apply, Prod.ext_iff, and_assoc]

omit [Fintype κ] [DecidableEq κ] in
private theorem mem_range_liftH'_add {A B : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ)))
    (hB : B ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    A + B ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩; rcases hB with ⟨B₀, rfl⟩
  refine ⟨A₀ + B₀, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  simp only [liftH'_apply, Matrix.add_apply]
  by_cases hh : h = h' <;> simp [hh]

omit [Fintype κ] [DecidableEq κ] in
private theorem mem_range_liftH'_sub {A B : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ)))
    (hB : B ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    A - B ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩; rcases hB with ⟨B₀, rfl⟩
  refine ⟨A₀ - B₀, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  simp only [liftH'_apply, Matrix.sub_apply]
  by_cases hh : h = h' <;> simp [hh]

omit [Fintype κ] [DecidableEq κ] in
private theorem mem_range_liftH'_smul (z : ℂ) {A : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    z • A ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩
  refine ⟨z • A₀, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  simp [liftH'_apply]

private theorem mem_range_liftH'_sum {ι : Type*} (s : Finset ι)
    {A : ι → CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : ∀ i ∈ s, A i ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    ∑ i ∈ s, A i ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  refine Finset.sum_induction A (· ∈ Set.range (liftH' P (k := k) (κ := κ)))
    (fun _ _ => mem_range_liftH'_add P) ?_ hA
  refine ⟨0, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  simp [liftH'_apply]

omit [DecidableEq κ] in
private theorem liftH'_mul (A₀ B₀ : CMatrix ((Fin 2 × TC.Dat k) × LowEnv P k κ)) :
    liftH' P A₀ * liftH' P B₀ = liftH' P (A₀ * B₀) := by
  ext a b
  calc (liftH' P A₀ * liftH' P B₀) a b
      = ∑ j, ((1 : CMatrix (Fin 2)) ⊗ₖ A₀) (refH'Equiv P k κ a) (refH'Equiv P k κ j) *
          ((1 : CMatrix (Fin 2)) ⊗ₖ B₀) (refH'Equiv P k κ j) (refH'Equiv P k κ b) := by
            simp [Matrix.mul_apply, liftH', Matrix.submatrix_apply]
    _ = ∑ x, ((1 : CMatrix (Fin 2)) ⊗ₖ A₀) (refH'Equiv P k κ a) x *
          ((1 : CMatrix (Fin 2)) ⊗ₖ B₀) x (refH'Equiv P k κ b) :=
            (refH'Equiv P k κ).sum_comp (fun x =>
              ((1 : CMatrix (Fin 2)) ⊗ₖ A₀) (refH'Equiv P k κ a) x *
                ((1 : CMatrix (Fin 2)) ⊗ₖ B₀) x (refH'Equiv P k κ b))
    _ = (((1 : CMatrix (Fin 2)) ⊗ₖ A₀) * ((1 : CMatrix (Fin 2)) ⊗ₖ B₀))
          (refH'Equiv P k κ a) (refH'Equiv P k κ b) := rfl
    _ = liftH' P (A₀ * B₀) a b := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl

private theorem mem_range_liftH'_mul {A B : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ)))
    (hB : B ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    A * B ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩; rcases hB with ⟨B₀, rfl⟩
  exact ⟨A₀ * B₀, (liftH'_mul P A₀ B₀).symm⟩

omit [Fintype κ] [DecidableEq κ] in
private theorem mem_range_liftH'_conjTranspose {A : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    Aᴴ ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩
  refine ⟨A₀ᴴ, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  simp only [Matrix.conjTranspose_apply, liftH'_apply]
  by_cases hh : h = h' <;> simp [hh, eq_comm]

private theorem mem_range_liftH'_inv {A : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hA : A ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    A⁻¹ ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rcases hA with ⟨A₀, rfl⟩
  by_cases hu : IsUnit A₀.det
  · refine ⟨A₀⁻¹, ?_⟩
    symm
    refine Matrix.inv_eq_right_inv ?_
    rw [liftH'_mul, Matrix.mul_nonsing_inv A₀ hu]
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    rw [liftH'_apply]
    by_cases hh : h = h' <;> simp [hh, Matrix.one_apply, Prod.ext_iff, and_assoc]
  · have hnu : ¬ IsUnit (liftH' P A₀).det := by
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
        (by rwa [isUnit_iff_ne_zero, not_not] at hu)
      let w : LC.Ref k × LowEnv P k κ → ℂ := fun q => if q.1.2.2 = 0 then v ((q.1.1, q.1.2.1), q.2) else 0
      have hw0 : w ≠ 0 := by
        intro hw; apply hv0; funext ⟨⟨c, u⟩, e⟩
        simpa [w] using congrFun hw ((c, u, 0), e)
      have hMw : liftH' P A₀ *ᵥ w = 0 := by
        funext ⟨⟨c, u, h⟩, e⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftH'_apply, w, Pi.zero_apply]
        by_cases hh : h = 0
        · subst hh
          have hsum : ∑ c', ∑ u', ∑ h', ∑ e',
              (if (0 : Fin 2) = h' then A₀ ((c, u), e) ((c', u'), e') else 0) *
                (if h' = 0 then v ((c', u'), e') else 0) = (A₀ *ᵥ v) ((c, u), e) := by
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun u' _ => ?_
            rw [Finset.sum_eq_single 0]
            · simp
            · intro h' _ hh'; simp [hh']
            · intro h0; exact absurd (Finset.mem_univ _) h0
          rw [hsum, congrFun hAv ((c, u), e), Pi.zero_apply]
        · refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun u' _ =>
            Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun e' _ => ?_
          by_cases h'0 : h' = 0
          · subst h'0; simp [hh]
          · simp [h'0]
      rw [isUnit_iff_ne_zero, not_not]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hMw⟩
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu]
    refine ⟨0, ?_⟩
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    simp [liftH'_apply]

omit [Fintype κ] in
private theorem mem_range_liftH'_op1 (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)) :
    (refEnvRegs P.L k κ).op1 a A ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  cases a with
  | out =>
    refine ⟨0, ?_⟩
    rw [refEnvRegs, TC.Regs.refEnv_op1_out]
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    simp [liftH'_apply]
  | ref =>
    refine ⟨fun ((c, u), e) ((c', u'), e') => if c = c' ∧ e = e' then A u u' else 0, ?_⟩
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    rw [liftH'_apply, refEnvRegs, TC.Regs.refEnv_op1_ref]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, TC.Lens.link,
      refDataLens, TC.Lens.snd, TC.Lens.fst, TC.Lens.whole]
    by_cases h1 : c = c' <;> by_cases h2 : h = h' <;> by_cases h3 : e = e' <;>
      simp [h1, h2, h3, Prod.ext_iff]
  | slotIn s =>
    refine ⟨fun q q' => if q.1 = q'.1 then (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) s).op A q.2 q'.2 else 0, ?_⟩
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    rw [liftH'_apply, refEnvRegs, TC.Regs.refEnv_op1_slotIn]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases hc : c = c' <;> by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hc, hu, hh]
  | slotOut s =>
    refine ⟨fun q q' => if q.1 = q'.1 then (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) s).op A q.2 q'.2 else 0, ?_⟩
    ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
    rw [liftH'_apply, refEnvRegs, TC.Regs.refEnv_op1_slotOut]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases hc : c = c' <;> by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hc, hu, hh]

private theorem mem_range_liftH'_bellAt {a b : TC.Addr P.L} (hab : a ≠ b) :
    (refEnvRegs P.L k κ).bellAt a b ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rw [bellAt_eq_sum_single (refEnvRegs P.L k κ) hab]
  exact mem_range_liftH'_smul P _ (mem_range_liftH'_sum P _ fun _ _ =>
    mem_range_liftH'_sum P _ fun _ _ =>
      mem_range_liftH'_mul P (mem_range_liftH'_op1 P a _) (mem_range_liftH'_op1 P b _))

private theorem mem_range_liftH'_avAt (a : TC.Addr P.L) {M : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hM : M ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    (refEnvRegs P.L k κ).avAt a M ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rw [(refEnvRegs P.L k κ).avAt_apply]
  have hQ : (1 - (refEnvRegs P.L k κ).op1 a 1) ∈ Set.range (liftH' P (k := k) (κ := κ)) :=
    mem_range_liftH'_sub P (mem_range_liftH'_one P) (mem_range_liftH'_op1 P a 1)
  exact mem_range_liftH'_add P
    (mem_range_liftH'_smul P _ (mem_range_liftH'_sum P _ fun _ _ =>
      mem_range_liftH'_sum P _ fun _ _ =>
        mem_range_liftH'_mul P (mem_range_liftH'_mul P (mem_range_liftH'_op1 P a _) hM)
          (mem_range_liftH'_op1 P a _)))
    (mem_range_liftH'_mul P (mem_range_liftH'_mul P hQ hM) hQ)

private theorem mem_range_liftH'_ptAt (a : TC.Addr P.L) {M : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hM : M ∈ Set.range (liftH' P (k := k) (κ := κ))) :
    (refEnvRegs P.L k κ).ptAt a M ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  rw [(refEnvRegs P.L k κ).ptAt_apply]
  have hQ : (1 - (refEnvRegs P.L k κ).op1 a 1) ∈ Set.range (liftH' P (k := k) (κ := κ)) :=
    mem_range_liftH'_sub P (mem_range_liftH'_one P) (mem_range_liftH'_op1 P a 1)
  exact mem_range_liftH'_add P
    (mem_range_liftH'_sum P _ fun _ _ =>
      mem_range_liftH'_sum P _ fun _ _ =>
        mem_range_liftH'_mul P (mem_range_liftH'_mul P (mem_range_liftH'_op1 P a _) hM)
          (mem_range_liftH'_op1 P a _))
    (mem_range_liftH'_mul P (mem_range_liftH'_mul P hQ hM) hQ)

omit [Fintype κ] in
private theorem mem_range_liftH'_tagPProjEnv (j : Fin P.L) :
    tagPProjEnv P k κ j ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  refine ⟨Matrix.diagonal fun q => if isSlotTagP P j (q.2 j) then 1 else 0, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  rw [liftH'_apply]
  simp only [tagPProjEnv, Matrix.diagonal_apply, Prod.ext_iff]
  by_cases h1 : c = c' <;> by_cases h2 : u = u' <;> by_cases h3 : h = h' <;>
    by_cases h4 : e = e' <;> simp [h1, h2, h3, h4]

private theorem mem_range_liftH'_tagCProjEnv (j : Fin P.L) :
    tagCProjEnv P k κ j ∈ Set.range (liftH' P (k := k) (κ := κ)) := by
  refine ⟨Matrix.diagonal fun q => if isSlotTagC P j (q.2 j) then 1 else 0, ?_⟩
  ext ⟨⟨c, u, h⟩, e⟩ ⟨⟨c', u', h'⟩, e'⟩
  rw [liftH'_apply]
  simp only [tagCProjEnv, Matrix.diagonal_apply, Prod.ext_iff]
  by_cases h1 : c = c' <;> by_cases h2 : u = u' <;> by_cases h3 : h = h' <;>
    by_cases h4 : e = e' <;> simp [h1, h2, h3, h4]

omit [Fintype κ] in
private theorem continuous_op1_refEnv {Θ : Type*} [TopologicalSpace Θ] (a : TC.Addr P.L)
    {f : Θ → CMatrix (TC.Dat k)} (hf : Continuous f) :
    Continuous fun ϕ : Θ => (refEnvRegs P.L k κ).op1 a (f ϕ) := by
  refine continuous_matrix fun q₁ q₂ => ?_
  simp only [TC.Regs.op1_apply]
  cases ((refEnvRegs P.L k κ).lens a).link q₁ q₂ with
  | none => exact continuous_const
  | some p => exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hf)

private theorem continuous_avAt_refEnv {Θ : Type*} [TopologicalSpace Θ] (a : TC.Addr P.L)
    {f : Θ → CMatrix (LC.Ref k × LowEnv P k κ)} (hf : Continuous f) :
    Continuous fun ϕ : Θ => (refEnvRegs P.L k κ).avAt a (f ϕ) := by
  simp_rw [(refEnvRegs P.L k κ).avAt_apply]
  refine Continuous.add
    (Continuous.smul continuous_const (continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ =>
        (continuous_const.matrix_mul hf).matrix_mul continuous_const))
    ((continuous_const.matrix_mul hf).matrix_mul continuous_const)

end LAppNormLowAux

theorem BHtSet_isHermitian (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {S : Finset (Fin P.L)}
    (hS : S ⊆ slotSet P (!π)) (t : Fin P.L) :
    (BHtSet P k κ π θ lam D₀ E₀ H S t).IsHermitian := by
  unfold BHtSet
  split_ifs with ht
  · have hsc : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsc, Matrix.conjTranspose_sum]
    refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun s hs => ?_)
    have hs_mem : s ∈ slotSet P (!π) := hS (Finset.mem_filter.mp hs).1
    have hst : s < t := (Finset.mem_filter.mp hs).2
    set Ps := (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ
    set Bt := BtEnv P k κ π θ D₀ t
    set Est := EstEnv P k κ π lam E₀ s t -
      (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)
    have hPsH : Psᴴ = Ps := by
      rw [(refEnvRegs P.L k κ).op1_conjTranspose, (LC.pauli_transpose_isHermitian H).eq]
    have hBtH : Btᴴ = Bt := (BtEnv_posSemidef P π hθ D₀ t).isHermitian.eq
    have hEstH : Estᴴ = Est :=
      ((EstEnv_posSemidef P π hlam E₀ s t).isHermitian.sub
        ((refEnvRegs P.L k κ).avAt_posSemidef (Oreg t)
          (EstEnv_posSemidef P π hlam E₀ s t)).isHermitian).eq
    have hc_PB : Commute Ps Bt :=
      (weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
        (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg s).symm
        (fun j _ => (Ireg_ne_Oreg j s).symm) (Ireg_ne_Oreg t s).symm (LC.pauli H)ᵀ).symm
    have hc_BE : Commute Bt Est :=
      (BtEnv_commute_EstEnv P π θ lam D₀ E₀ hs_mem).sub_right
        (BtEnv_commute_avOut_EstEnv P π θ lam D₀ E₀ hs_mem)
    have hc_PE : Commute Ps Est :=
      (LAppNormLowAux.EstEnv_commute_op1_slotOut_of_ne P π lam E₀ hst.ne (LC.pauli H)ᵀ).symm.sub_right
        (LAppNormLowAux.avOut_EstEnv_commute_op1_slotOut_of_ne P π lam E₀ hst.ne
          (LC.pauli H)ᵀ).symm
    calc (Ps * Bt * Est)ᴴ
        = Estᴴ * (Btᴴ * Psᴴ) := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      _ = Est * (Bt * Ps) := by rw [hEstH, hBtH, hPsH]
      _ = Est * (Ps * Bt) := by rw [hc_PB.symm.eq]
      _ = (Est * Ps) * Bt := by rw [Matrix.mul_assoc]
      _ = (Ps * Est) * Bt := by rw [hc_PE.symm.eq]
      _ = Ps * (Est * Bt) := by rw [Matrix.mul_assoc]
      _ = Ps * (Bt * Est) := by rw [hc_BE.symm.eq]
      _ = Ps * Bt * Est := by rw [Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

theorem BHt_isHermitian (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (t : Fin P.L) :
    (BHt P k κ π θ lam D₀ E₀ H t).IsHermitian :=
  BHtSet_isHermitian P π hθ hlam D₀ E₀ H (Finset.Subset.refl _) t

theorem BHtSet_mul_tagPProjEnv (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {S : Finset (Fin P.L)}
    (hS : S ⊆ slotSet P (!π)) (t : Fin P.L) :
    BHtSet P k κ π θ lam D₀ E₀ H S t * tagPProjEnv P k κ t =
      BHtSet P k κ π θ lam D₀ E₀ H S t := by
  have h := congrArg (fun M : CMatrix (LC.Ref k × LowEnv P k κ) => Mᴴ)
    (tagPProjEnv_mul_BHtSet P π θ lam D₀ E₀ H S t)
  dsimp only at h
  rwa [Matrix.conjTranspose_mul, (BHtSet_isHermitian P π hθ hlam D₀ E₀ H hS t).eq,
    (tagPProjEnv_isHermitian P t).eq] at h

theorem BHtSet_suppLE (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (S : Finset (Fin P.L)) (t : Fin P.L) :
    LC.SuppLE (t : ℕ) (BHtSet P k κ π θ lam D₀ E₀ H S t) := by
  unfold BHtSet
  split_ifs with ht
  · refine LC.SuppLT.smul (LC.SuppLT.sum _ fun s hs => ?_) _
    have hst : s < t := (Finset.mem_filter.mp hs).2
    have hPs : LC.SuppLT ((t : ℕ) + 1) ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) :=
      LAppNormLowAux.op1_slotOut_suppLT P (Nat.lt_succ_of_lt hst) _
    have hBt : LC.SuppLT ((t : ℕ) + 1) (BtEnv P k κ π θ D₀ t) :=
      BtEnv_suppLE P π hθ D₀ t
    have hEst : LC.SuppLT ((t : ℕ) + 1) (EstEnv P k κ π lam E₀ s t) :=
      EstEnv_suppLE P π hlam E₀ hst.le
    have hAv : LC.SuppLT ((t : ℕ) + 1) ((refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) :=
      avOut_EstEnv_suppLE P π hlam E₀ hst.le
    exact (hPs.mul hBt).mul (hEst.sub hAv)
  · exact LC.suppLT_zero _

theorem BHt_suppLE (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (t : Fin P.L) :
    LC.SuppLE (t : ℕ) (BHt P k κ π θ lam D₀ E₀ H t) :=
  BHtSet_suppLE P π hθ hlam D₀ E₀ H _ t

theorem BHtSet_centered (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π)) (t : Fin P.L) :
    LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso t
      (BHtSet P k κ π θ lam D₀ E₀ H S t) := by
  by_cases ht : t ∈ slotSet P π
  · rw [BHtSet_eq_BtEnv_mul P π θ lam D₀ E₀ H S ht, Finset.mul_sum]
    refine LC.CenteredTest.smul ?_ _
    refine Finset.sum_induction _
      (LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso t)
      (fun _ _ => LC.CenteredTest.add) (LC.centeredTest_zero t) fun s hs => ?_
    have hst : s < t := (Finset.mem_filter.mp hs).2
    let ℛ := refEnvRegs P.L k κ
    let Xs := BtEnv P k κ π θ D₀ t * ℛ.op1 (Oreg s) (LC.pauli H)ᵀ
    let Yst := EstEnv P k κ π lam E₀ s t - ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)
    have hXs_comm : ∀ A, Commute Xs (ℛ.op1 (Oreg t) A) := fun A =>
      (weightB_commute_op1 ℛ (tagPProjEnv P k κ) (slotSet P π) (tagPProjEnv_commute_op1 P)
        θ D₀ t (ref_ne_Oreg t).symm (fun j _ => (Ireg_ne_Oreg j t).symm)
        (Ireg_ne_Oreg t t).symm A).mul_left
        (ℛ.op1_commute (fun h => hst.ne (Oreg_injective h)) _ A)
    have hP1 : ℛ.op1 (Oreg t) 1 * tagPProjEnv P k κ t = tagPProjEnv P k κ t := by
      rw [← (tagPProjEnv_commute_op1 P t (Oreg t) 1).eq]
      exact tagPProjEnv_mul_op1_slotOut_one P t
    have htag_E_l : tagPProjEnv P k κ t * EstEnv P k κ π lam E₀ s t =
        EstEnv P k κ π lam E₀ s t := tagPProjEnv_mul_EstEnv P π lam E₀ s t
    have htag_E_r : EstEnv P k κ π lam E₀ s t * tagPProjEnv P k κ t =
        EstEnv P k κ π lam E₀ s t := by
      rw [← (LAppNormLowAux.tagPProjEnv_commute_EstEnv P π lam E₀ s t).eq, htag_E_l]
    have htag_av_l : tagPProjEnv P k κ t * ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) =
        ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) := by
      rw [← ℛ.avAt_mul_left (tagPProjEnv_commute_op1 P t (Oreg t)), htag_E_l]
    have htag_av_r : ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) * tagPProjEnv P k κ t =
        ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) := by
      rw [← ℛ.avAt_mul_right (tagPProjEnv_commute_op1 P t (Oreg t)), htag_E_r]
    have hY_proj : ℛ.op1 (Oreg t) 1 * Yst * ℛ.op1 (Oreg t) 1 = Yst := by
      have hl : ℛ.op1 (Oreg t) 1 * Yst = Yst := by
        have h1 : ℛ.op1 (Oreg t) 1 * EstEnv P k κ π lam E₀ s t = EstEnv P k κ π lam E₀ s t := by
          rw [← htag_E_l, ← Matrix.mul_assoc, hP1]
        have h2 : ℛ.op1 (Oreg t) 1 * ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) =
            ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) := by
          rw [← htag_av_l, ← Matrix.mul_assoc, hP1]
        change ℛ.op1 (Oreg t) 1 * (EstEnv P k κ π lam E₀ s t - ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) = _
        rw [Matrix.mul_sub, h1, h2]
      have hr : Yst * ℛ.op1 (Oreg t) 1 = Yst := by
        have h1 : EstEnv P k κ π lam E₀ s t * ℛ.op1 (Oreg t) 1 = EstEnv P k κ π lam E₀ s t := by
          rw [← htag_E_r, Matrix.mul_assoc, tagPProjEnv_mul_op1_slotOut_one P t]
        have h2 : ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) * ℛ.op1 (Oreg t) 1 =
            ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) := by
          rw [← htag_av_r, Matrix.mul_assoc, tagPProjEnv_mul_op1_slotOut_one P t]
        change (EstEnv P k κ π lam E₀ s t - ℛ.avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) * ℛ.op1 (Oreg t) 1 = _
        rw [Matrix.sub_mul, h1, h2]
      rw [hl, hr]
    have hM_proj : ℛ.op1 (Oreg t) 1 * (Xs * Yst) * ℛ.op1 (Oreg t) 1 = Xs * Yst := by
      calc ℛ.op1 (Oreg t) 1 * (Xs * Yst) * ℛ.op1 (Oreg t) 1
          = (ℛ.op1 (Oreg t) 1 * Xs) * Yst * ℛ.op1 (Oreg t) 1 := by simp only [Matrix.mul_assoc]
        _ = Xs * (ℛ.op1 (Oreg t) 1 * Yst * ℛ.op1 (Oreg t) 1) := by
            rw [← (hXs_comm 1).eq]; simp only [Matrix.mul_assoc]
        _ = Xs * Yst := by rw [hY_proj]
    have hav : ℛ.avAt (Oreg t) (Xs * Yst) = 0 := by
      rw [ℛ.avAt_mul_left hXs_comm, map_sub, avAt_avAt, sub_self, Matrix.mul_zero]
    have heq : BtEnv P k κ π θ D₀ t * (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * Yst) = Xs * Yst := by
      simp only [Xs, Matrix.mul_assoc]
    rw [heq]
    exact slotOp_conjTranspose_mul_centered P S_sec pA ηA pB ηB r ϕ t (Xs * Yst) hM_proj hav
  · rw [BHtSet_eq_zero_of_notMem P π θ lam D₀ E₀ H S ht]
    exact LC.centeredTest_zero t

theorem BHt_centered (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (t : Fin P.L) :
    LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso t
      (BHt P k κ π θ lam D₀ E₀ H t) :=
  BHtSet_centered P S_sec pA ηA pB ηB r ϕ π θ lam D₀ E₀ H (Finset.Subset.refl _) t

/-- `BHtSet` is independent of the reference qubit `h'` (definitionally `LC.IndepH'`). -/
theorem BHtSet_indepH' (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    (S : Finset (Fin P.L)) (t : Fin P.L)
    (c c' : Fin 2) (u u' : TC.Dat k) (h h' : Fin 2) (e e' : LowEnv P k κ) :
    BHtSet P k κ π θ lam D₀ E₀ H S t ((c, u, h), e) ((c', u', h'), e') =
      if h = h' then BHtSet P k κ π θ lam D₀ E₀ H S t ((c, u, 0), e) ((c', u', 0), e')
      else 0 := by
  have hmem : BHtSet P k κ π θ lam D₀ E₀ H S t ∈
      Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) := by
    unfold BHtSet
    split_ifs with ht
    · refine LAppNormLowAux.mem_range_liftH'_smul P _
        (LAppNormLowAux.mem_range_liftH'_sum P _ fun s hs => ?_)
      have hst : s < t := (Finset.mem_filter.mp hs).2
      have hKt : KtEnv P k κ π θ t ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_inv P (LAppNormLowAux.mem_range_liftH'_add P
          (LAppNormLowAux.mem_range_liftH'_one P) (LAppNormLowAux.mem_range_liftH'_smul P _
            (LAppNormLowAux.mem_range_liftH'_sum P _ fun j _ =>
              LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_tagPProjEnv P j)
                (LAppNormLowAux.mem_range_liftH'_bellAt P (ref_ne_Ireg j)))))
      have hLt : LtEnv P k κ t ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_tagPProjEnv P t)
          (LAppNormLowAux.mem_range_liftH'_bellAt P (ref_ne_Ireg t))
      have hBt : BtEnv P k κ π θ D₀ t ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_mul P
          (LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_mul P
            (LAppNormLowAux.mem_range_liftH'_conjTranspose P
              (LAppNormLowAux.mem_range_liftH'_op1 P .ref D₀)) hKt) hLt) hKt)
          (LAppNormLowAux.mem_range_liftH'_op1 P .ref D₀)
      have hRs : RsEnv P k κ π lam s ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_ptAt P (Ireg s)
          (LAppNormLowAux.mem_range_liftH'_inv P (LAppNormLowAux.mem_range_liftH'_add P
            (LAppNormLowAux.mem_range_liftH'_one P) (LAppNormLowAux.mem_range_liftH'_smul P _
              (LAppNormLowAux.mem_range_liftH'_sum P _ fun i hi =>
                LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_tagCProjEnv P i)
                  (LAppNormLowAux.mem_range_liftH'_bellAt P
                    (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm))))))
      have hPst : PstEnv P k κ s t ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_mul P
          (LAppNormLowAux.mem_range_liftH'_tagCProjEnv P s)
          (LAppNormLowAux.mem_range_liftH'_tagPProjEnv P t))
          (LAppNormLowAux.mem_range_liftH'_bellAt P (Ireg_ne_Oreg s t))
      have hEst : EstEnv P k κ π lam E₀ s t ∈ Set.range (LAppNormLowAux.liftH' P (k := k) (κ := κ)) :=
        LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_mul P
          (LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_mul P
            (LAppNormLowAux.mem_range_liftH'_conjTranspose P
              (LAppNormLowAux.mem_range_liftH'_op1 P (Oreg t) E₀)) hRs) hPst) hRs)
          (LAppNormLowAux.mem_range_liftH'_op1 P (Oreg t) E₀)
      exact LAppNormLowAux.mem_range_liftH'_mul P
        (LAppNormLowAux.mem_range_liftH'_mul P (LAppNormLowAux.mem_range_liftH'_op1 P (Oreg s) _) hBt)
        (LAppNormLowAux.mem_range_liftH'_sub P hEst (LAppNormLowAux.mem_range_liftH'_avAt P (Oreg t) hEst))
    · exact ⟨0, by ext ⟨⟨c₁, u₁, h₁⟩, e₁⟩ ⟨⟨c₂, u₂, h₂⟩, e₂⟩; simp [LAppNormLowAux.liftH'_apply]⟩
  rcases hmem with ⟨M₀, hM₀⟩
  rw [← hM₀, LAppNormLowAux.liftH'_apply, LAppNormLowAux.liftH'_apply, if_pos rfl]

/-- `BHt` is independent of the reference qubit `h'` (definitionally `LC.IndepH'`). -/
theorem BHt_indepH' (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    (t : Fin P.L)
    (c c' : Fin 2) (u u' : TC.Dat k) (h h' : Fin 2) (e e' : LowEnv P k κ) :
    BHt P k κ π θ lam D₀ E₀ H t ((c, u, h), e) ((c', u', h'), e') =
      if h = h' then BHt P k κ π θ lam D₀ E₀ H t ((c, u, 0), e) ((c', u', 0), e')
      else 0 :=
  BHtSet_indepH' P π θ lam D₀ E₀ H _ t c c' u u' h h' e e'

theorem BHtSet_comm_BtEnv (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π)) (t : Fin P.L) :
    Commute (BHtSet P k κ π θ lam D₀ E₀ H S t) (BtEnv P k κ π θ D₀ t) := by
  unfold BHtSet
  split_ifs with ht
  · refine (Commute.sum_left _ _ _ fun s hs => ?_).smul_left _
    have hs_mem : s ∈ slotSet P (!π) := hS (Finset.mem_filter.mp hs).1
    have hcP : Commute ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) (BtEnv P k κ π θ D₀ t) :=
      (weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
        (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg s).symm
        (fun j _ => (Ireg_ne_Oreg j s).symm) (Ireg_ne_Oreg t s).symm (LC.pauli H)ᵀ).symm
    have hcE : Commute (EstEnv P k κ π lam E₀ s t -
        (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t))
        (BtEnv P k κ π θ D₀ t) :=
      (BtEnv_commute_EstEnv P π θ lam D₀ E₀ hs_mem).symm.sub_left
        (BtEnv_commute_avOut_EstEnv P π θ lam D₀ E₀ hs_mem).symm
    exact (hcP.mul_left (Commute.refl _)).mul_left hcE
  · exact Commute.zero_left _

theorem BHt_comm_BtEnv (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    (t : Fin P.L) :
    Commute (BHt P k κ π θ lam D₀ E₀ H t) (BtEnv P k κ π θ D₀ t) :=
  BHtSet_comm_BtEnv P π θ lam D₀ E₀ H (Finset.Subset.refl _) t

theorem continuous_BHtSet {Θ : Type*} [TopologicalSpace Θ] (π : Bool) (θ lam : ℝ)
    {D_op E_op : Θ → CMatrix (TC.Dat k)} (hD : Continuous D_op) (hE : Continuous E_op)
    (H : LC.PIdx k) (S : Finset (Fin P.L)) (t : Fin P.L) :
    Continuous fun ϕ : Θ => BHtSet P k κ π θ lam (D_op ϕ) (E_op ϕ) H S t := by
  unfold BHtSet
  split_ifs with ht
  · refine Continuous.smul continuous_const (continuous_finsetSum _ fun s _ => ?_)
    have hD' := LAppNormLowAux.continuous_op1_refEnv P (k := k) (κ := κ) .ref hD
    have hE' := LAppNormLowAux.continuous_op1_refEnv P (k := k) (κ := κ) (Oreg t) hE
    have hBt : Continuous fun ϕ : Θ => BtEnv P k κ π θ (D_op ϕ) t := by
      simp only [BtEnv, weightB]
      exact ((((hD'.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul continuous_const).matrix_mul hD'
    have hEst : Continuous fun ϕ : Θ => EstEnv P k κ π lam (E_op ϕ) s t := by
      simp only [EstEnv, weightEAt]
      exact ((((hE'.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul continuous_const).matrix_mul hE'
    exact (continuous_const.matrix_mul hBt).matrix_mul
      (hEst.sub (LAppNormLowAux.continuous_avAt_refEnv P (Oreg t) hEst))
  · exact continuous_const

theorem continuous_BHt {Θ : Type*} [TopologicalSpace Θ] (π : Bool) (θ lam : ℝ)
    {D_op E_op : Θ → CMatrix (TC.Dat k)} (hD : Continuous D_op) (hE : Continuous E_op)
    (H : LC.PIdx k) (t : Fin P.L) :
    Continuous fun ϕ : Θ => BHt P k κ π θ lam (D_op ϕ) (E_op ϕ) H t :=
  continuous_BHtSet P π θ lam hD hE H _ t

end BHDefs

/-! ### Auxiliary-`Y` embedding and `O_t → Y` replacement (`[L23]`(1)) -/

section ReplaceY

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Embed a run-space vector `v : LowOmega P k κ → ℂ` into the enlarged-reference space
`LC.Omega P (Dat k × Ref k)` with the auxiliary register `Y` set to `y`. -/
def embedY (y : TC.Dat k) (v : LowOmega P k κ → ℂ) :
    LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
  fun ω => if ω.2.1.1 = y then v (ω.1, ω.2.1.2, ω.2.2) else 0

variable (k κ) in
/-- Embed an output vector `v : LowOmegaOut P k κ → ℂ` into the enlarged-reference space
`LC.OmegaOut P (Dat k × Ref k)` with the auxiliary register `Y` set to `y`. -/
def embedYOut (y : TC.Dat k) (v : LowOmegaOut P k κ → ℂ) :
    LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
  fun ω => if ω.2.1.1 = y then v (ω.1, ω.2.1.2, ω.2.2) else 0

theorem sum_normSq_embedY (y : TC.Dat k) (v : LowOmega P k κ → ℂ) :
    ∑ ω, ‖embedY P k κ y v ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
  rw [Fintype.sum_prod_type (f := fun ω : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) =>
        ‖embedY P k κ y v ω‖ ^ 2),
      Fintype.sum_prod_type (f := fun ω : LowOmega P k κ => ‖v ω‖ ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ, ‖embedY P k κ y v (a, q)‖ ^ 2
      = ∑ qr : TC.Dat k × LC.Ref k, ∑ e : LowEnv P k κ, ‖embedY P k κ y v (a, qr, e)‖ ^ 2 :=
          Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
            ‖embedY P k κ y v (a, q)‖ ^ 2)
    _ = ∑ y' : TC.Dat k, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
          ‖embedY P k κ y v (a, (y', r), e)‖ ^ 2 :=
          Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
            ∑ e : LowEnv P k κ, ‖embedY P k κ y v (a, qr, e)‖ ^ 2)
    _ = ∑ r : LC.Ref k, ∑ e : LowEnv P k κ, ‖v (a, r, e)‖ ^ 2 := by
          rw [Finset.sum_eq_single y]
          · simp [embedY]
          · intro y' _ hy'
            exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun e _ => by simp [embedY, hy']
          · intro h; exact absurd (Finset.mem_univ y) h
    _ = ∑ q : LC.Ref k × LowEnv P k κ, ‖v (a, q)‖ ^ 2 :=
          (Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ => ‖v (a, q)‖ ^ 2)).symm

theorem sum_normSq_embedYOut (y : TC.Dat k) (v : LowOmegaOut P k κ → ℂ) :
    ∑ ω, ‖embedYOut P k κ y v ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
  rw [Fintype.sum_prod_type (f := fun ω : LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) =>
        ‖embedYOut P k κ y v ω‖ ^ 2),
      Fintype.sum_prod_type (f := fun ω : LowOmegaOut P k κ => ‖v ω‖ ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ, ‖embedYOut P k κ y v (a, q)‖ ^ 2
      = ∑ qr : TC.Dat k × LC.Ref k, ∑ e : LowEnv P k κ, ‖embedYOut P k κ y v (a, qr, e)‖ ^ 2 :=
          Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
            ‖embedYOut P k κ y v (a, q)‖ ^ 2)
    _ = ∑ y' : TC.Dat k, ∑ r : LC.Ref k, ∑ e : LowEnv P k κ,
          ‖embedYOut P k κ y v (a, (y', r), e)‖ ^ 2 :=
          Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
            ∑ e : LowEnv P k κ, ‖embedYOut P k κ y v (a, qr, e)‖ ^ 2)
    _ = ∑ r : LC.Ref k, ∑ e : LowEnv P k κ, ‖v (a, r, e)‖ ^ 2 := by
          rw [Finset.sum_eq_single y]
          · simp [embedYOut]
          · intro y' _ hy'
            exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun e _ => by simp [embedYOut, hy']
          · intro h; exact absurd (Finset.mem_univ y) h
    _ = ∑ q : LC.Ref k × LowEnv P k κ, ‖v (a, q)‖ ^ 2 :=
          (Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ => ‖v (a, q)‖ ^ 2)).symm

theorem embedY_blankFrom {τ : ℕ} (y : TC.Dat k) {v : LowOmega P k κ → ℂ}
    (hv : LC.BlankFrom P τ v) : LC.BlankFrom P τ (embedY P k κ y v) := by
  intro j hj
  funext ⟨a, ⟨y', r⟩, e⟩
  have h1 := congrFun (hv j hj) (a, r, e)
  simp only [LC.blankProj, Matrix.mulVec_diagonal, embedY] at h1 ⊢
  by_cases hy : y' = y <;> simp [hy, h1]

theorem embedY_history (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (y : TC.Dat k)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (τ : ℕ) :
    embedY P k κ y (LC.history P VA VB ψ τ) =
      LC.history P VA VB (fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0) τ := by
  induction τ with
  | zero =>
    funext ⟨a, ⟨y', r⟩, e⟩
    simp only [embedY, LC.history_zero, LC.initVec]
    split_ifs <;> simp
  | succ τ ih =>
    by_cases hτ : τ < P.L
    · rw [LC.history_succ P VA VB ψ hτ, LC.history_succ P VA VB _ hτ, ← ih]
      let j : Fin P.L := ⟨τ, hτ⟩
      have hmid : ∀ u : LowOmega P k κ → ℂ,
          embedY P k κ y (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ u) =
            LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ
              embedY P k κ y u := by
        intro u; funext ⟨a, ⟨y', r⟩, e⟩
        simp only [embedY, Matrix.mulVec, dotProduct, LC.midOp,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases hy : y' = y
        · rw [if_pos hy]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          dsimp only
          trans ∑ q : LC.Ref k × LowEnv P k κ,
              (P.mid j a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
          · exact Finset.sum_congr rfl fun q _ => by
              rw [show (if (r, e) = q then (1 : ℂ) else 0) = if r = q.1 ∧ e = q.2 then 1 else 0 from
                if_congr Prod.ext_iff rfl rfl]
          calc ∑ q : LC.Ref k × LowEnv P k κ,
                  (P.mid j a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
              = ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid j a a' * if r = r' ∧ e = e' then 1 else 0) * u (a', r', e') :=
                    Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                      (P.mid j a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q))
            _ = ∑ y'' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid j a a' * if (y' = y'' ∧ r = r') ∧ e = e' then 1 else 0) *
                    (if y'' = y then u (a', r', e') else 0) := by
                  symm
                  rw [Finset.sum_eq_single y]
                  · simp [hy]
                  · intro y'' _ hy''; exact Finset.sum_eq_zero fun r' _ =>
                      Finset.sum_eq_zero fun e' _ => by simp [hy'']
                  · intro h; exact absurd (Finset.mem_univ y) h
            _ = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid j a a' * if (y', r) = qr ∧ e = e' then 1 else 0) *
                    (if qr.1 = y then u (a', qr.2, e') else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
                    ∑ e' : LowEnv P k κ,
                      (P.mid j a a' * if (y', r) = qr ∧ e = e' then 1 else 0) *
                        (if qr.1 = y then u (a', qr.2, e') else 0))).trans ?_
                  refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun r' _ =>
                    Finset.sum_congr rfl fun e' _ => by simp [Prod.mk.injEq]
            _ = ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
                  (P.mid j a a' * if ((y', r), e) = q then 1 else 0) *
                    (if q.1.1 = y then u (a', q.1.2, q.2) else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
                    (P.mid j a a' * if ((y', r), e) = q then 1 else 0) *
                      (if q.1.1 = y then u (a', q.1.2, q.2) else 0))).trans ?_
                  refine Finset.sum_congr rfl fun qr _ => Finset.sum_congr rfl fun e' _ => by
                    simp [Prod.mk.injEq]
        · rw [if_neg hy]; symm
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases h1 : ω.2.1.1 = y
          · have h2 : ((y', r), e) ≠ ω.2 := fun hp =>
              hy ((congrArg (Prod.fst ∘ Prod.fst) hp).trans h1)
            simp [h1, h2]
          · simp [h1]
      have hslot : ∀ u : LowOmega P k κ → ℂ,
          embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB j *ᵥ u) =
            LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j *ᵥ embedY P k κ y u := by
        intro u; funext ⟨⟨x, m⟩, ⟨y', r⟩, e⟩
        simp only [embedY, Matrix.mulVec, dotProduct, LC.slotOp_apply, Prod.mk.injEq]
        by_cases hy : y' = y
        · rw [if_pos hy]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          calc ∑ q : LC.Ref k × LowEnv P k κ,
                  (if m = a'.2 ∧ r = q.1 ∧ Function.update e j none = q.2 then
                    (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                   else 0) * u (a', q)
              = ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (if m = a'.2 ∧ r = r' ∧ Function.update e j none = e' then
                    (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                   else 0) * u (a', r', e') :=
                    Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                      (if m = a'.2 ∧ r = q.1 ∧ Function.update e j none = q.2 then
                        (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                       else 0) * u (a', q))
            _ = ∑ y'' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (if m = a'.2 ∧ (y' = y'' ∧ r = r') ∧ Function.update e j none = e' then
                    (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                   else 0) * (if y'' = y then u (a', r', e') else 0) := by
                  symm
                  rw [Finset.sum_eq_single y]
                  · simp [hy]
                  · intro y'' _ hy''; exact Finset.sum_eq_zero fun r' _ =>
                      Finset.sum_eq_zero fun e' _ => by simp [hy'']
                  · intro h; exact absurd (Finset.mem_univ y) h
            _ = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
                  (if m = a'.2 ∧ (y', r) = qr ∧ Function.update e j none = e' then
                    (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                   else 0) * (if qr.1 = y then u (a', qr.2, e') else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
                    ∑ e' : LowEnv P k κ,
                      (if m = a'.2 ∧ (y', r) = qr ∧ Function.update e j none = e' then
                        (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                       else 0) * (if qr.1 = y then u (a', qr.2, e') else 0))).trans ?_
                  refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun r' _ =>
                    Finset.sum_congr rfl fun e' _ => by simp [Prod.mk.injEq]
            _ = ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
                  (if m = a'.2 ∧ (y', r) = q.1 ∧ Function.update e j none = q.2 then
                    (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                   else 0) * (if q.1.1 = y then u (a', q.1.2, q.2) else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
                    (if m = a'.2 ∧ (y', r) = q.1 ∧ Function.update e j none = q.2 then
                      (e j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x a'.1
                     else 0) * (if q.1.1 = y then u (a', q.1.2, q.2) else 0))).trans ?_
                  rfl
        · rw [if_neg hy]; symm
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases h1 : ω.2.1.1 = y
          · have h2 : (y', r) ≠ ω.2.1 := fun hp => hy ((congrArg Prod.fst hp).trans h1)
            simp [h1, h2]
          · simp [h1]
      rw [hmid, hslot]
    · rw [LC.history_succ_of_le P VA VB ψ (not_lt.mp hτ),
        LC.history_succ_of_le P VA VB _ (not_lt.mp hτ), ih]

theorem embedYOut_final (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (y : TC.Dat k)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    embedYOut P k κ y (LC.final P VA VB ψ) =
      LC.final P VA VB (fun p => if p.2.1 = y then ψ (p.1, p.2.2) else 0) := by
  rw [LC.final_def, LC.final_def, ← embedY_history P VA VB y ψ P.L]
  generalize LC.history P VA VB ψ P.L = u
  funext ⟨a, ⟨y', r⟩, e⟩
  simp only [embedYOut, embedY, Matrix.mulVec, dotProduct, LC.postOp,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y' = y
  · rw [if_pos hy]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    dsimp only
    trans ∑ q : LC.Ref k × LowEnv P k κ,
        (P.post a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
    · exact Finset.sum_congr rfl fun q _ => by
        rw [show (if (r, e) = q then (1 : ℂ) else 0) = if r = q.1 ∧ e = q.2 then 1 else 0 from
          if_congr Prod.ext_iff rfl rfl]
    calc ∑ q : LC.Ref k × LowEnv P k κ,
            (P.post a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
        = ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (P.post a a' * if r = r' ∧ e = e' then 1 else 0) * u (a', r', e') :=
              Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                (P.post a a' * if r = q.1 ∧ e = q.2 then 1 else 0) * u (a', q))
      _ = ∑ y'' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (P.post a a' * if (y' = y'' ∧ r = r') ∧ e = e' then 1 else 0) *
              (if y'' = y then u (a', r', e') else 0) := by
            symm
            rw [Finset.sum_eq_single y]
            · simp [hy]
            · intro y'' _ hy''; exact Finset.sum_eq_zero fun r' _ =>
                Finset.sum_eq_zero fun e' _ => by simp [hy'']
            · intro h; exact absurd (Finset.mem_univ y) h
      _ = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
            (P.post a a' * if (y', r) = qr ∧ e = e' then 1 else 0) *
              (if qr.1 = y then u (a', qr.2, e') else 0) := by
            symm
            refine (Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
              ∑ e' : LowEnv P k κ,
                (P.post a a' * if (y', r) = qr ∧ e = e' then 1 else 0) *
                  (if qr.1 = y then u (a', qr.2, e') else 0))).trans ?_
            refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun r' _ =>
              Finset.sum_congr rfl fun e' _ => by simp [Prod.mk.injEq]
      _ = ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
            (P.post a a' * if ((y', r), e) = q then 1 else 0) *
              (if q.1.1 = y then u (a', q.1.2, q.2) else 0) := by
            symm
            refine (Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
              (P.post a a' * if ((y', r), e) = q then 1 else 0) *
                (if q.1.1 = y then u (a', q.1.2, q.2) else 0))).trans ?_
            refine Finset.sum_congr rfl fun qr _ => Finset.sum_congr rfl fun e' _ => by
              simp [Prod.mk.injEq]
  · rw [if_neg hy]; symm
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h1 : ω.2.1.1 = y
    · have h2 : ((y', r), e) ≠ ω.2 := fun hp =>
        hy ((congrArg (Prod.fst ∘ Prod.fst) hp).trans h1)
      simp [h1, h2]
    · simp [h1]

theorem liftRun_toRefY_one_kron_embedY (M : CMatrix (LC.Ref k × LowEnv P k κ)) (y : TC.Dat k)
    (v : LowOmega P k κ → ℂ) :
    LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ M)) *ᵥ embedY P k κ y v =
      embedY P k κ y (LC.liftRun P M *ᵥ v) := by
  funext ⟨a, ⟨y', r⟩, e⟩
  simp only [embedY, Matrix.mulVec, dotProduct, LC.liftRun_apply,
    toRefY_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y' = y
  · rw [if_pos hy]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    calc ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
            (if a = a' then (if y' = q.1.1 then 1 else 0) * M (r, e) (q.1.2, q.2) else 0) *
              (if q.1.1 = y then v (a', q.1.2, q.2) else 0)
        = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then (if y' = qr.1 then 1 else 0) * M (r, e) (qr.2, e') else 0) *
              (if qr.1 = y then v (a', qr.2, e') else 0) :=
              Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
                (if a = a' then (if y' = q.1.1 then 1 else 0) * M (r, e) (q.1.2, q.2) else 0) *
                  (if q.1.1 = y then v (a', q.1.2, q.2) else 0))
      _ = ∑ y'' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then (if y' = y'' then 1 else 0) * M (r, e) (r', e') else 0) *
              (if y'' = y then v (a', r', e') else 0) :=
              Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
                ∑ e' : LowEnv P k κ,
                  (if a = a' then (if y' = qr.1 then 1 else 0) * M (r, e) (qr.2, e') else 0) *
                    (if qr.1 = y then v (a', qr.2, e') else 0))
      _ = ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then M (r, e) (r', e') else 0) * v (a', r', e') := by
            rw [Finset.sum_eq_single y]
            · simp [hy]
            · intro y'' _ hy''; exact Finset.sum_eq_zero fun r' _ =>
                Finset.sum_eq_zero fun e' _ => by simp [hy'']
            · intro h; exact absurd (Finset.mem_univ y) h
      _ = ∑ q : LC.Ref k × LowEnv P k κ,
            (if a = a' then M (r, e) q else 0) * v (a', q) :=
              (Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                (if a = a' then M (r, e) q else 0) * v (a', q))).symm
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h1 : ω.2.1.1 = y
    · simp [h1, hy]
    · simp [h1]

theorem lift_toRefY_one_kron_embedYOut (M : CMatrix (LC.Ref k × LowEnv P k κ)) (y : TC.Dat k)
    (v : LowOmegaOut P k κ → ℂ) :
    LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ M)) *ᵥ embedYOut P k κ y v =
      embedYOut P k κ y (LC.lift P M *ᵥ v) := by
  funext ⟨a, ⟨y', r⟩, e⟩
  simp only [embedYOut, Matrix.mulVec, dotProduct, LC.lift_apply,
    toRefY_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y' = y
  · rw [if_pos hy]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    calc ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
            (if a = a' then (if y' = q.1.1 then 1 else 0) * M (r, e) (q.1.2, q.2) else 0) *
              (if q.1.1 = y then v (a', q.1.2, q.2) else 0)
        = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then (if y' = qr.1 then 1 else 0) * M (r, e) (qr.2, e') else 0) *
              (if qr.1 = y then v (a', qr.2, e') else 0) :=
              Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
                (if a = a' then (if y' = q.1.1 then 1 else 0) * M (r, e) (q.1.2, q.2) else 0) *
                  (if q.1.1 = y then v (a', q.1.2, q.2) else 0))
      _ = ∑ y'' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then (if y' = y'' then 1 else 0) * M (r, e) (r', e') else 0) *
              (if y'' = y then v (a', r', e') else 0) :=
              Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
                ∑ e' : LowEnv P k κ,
                  (if a = a' then (if y' = qr.1 then 1 else 0) * M (r, e) (qr.2, e') else 0) *
                    (if qr.1 = y then v (a', qr.2, e') else 0))
      _ = ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
            (if a = a' then M (r, e) (r', e') else 0) * v (a', r', e') := by
            rw [Finset.sum_eq_single y]
            · simp [hy]
            · intro y'' _ hy''; exact Finset.sum_eq_zero fun r' _ =>
                Finset.sum_eq_zero fun e' _ => by simp [hy'']
            · intro h; exact absurd (Finset.mem_univ y) h
      _ = ∑ q : LC.Ref k × LowEnv P k κ,
            (if a = a' then M (r, e) q else 0) * v (a', q) :=
              (Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                (if a = a' then M (r, e) q else 0) * v (a', q))).symm
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h1 : ω.2.1.1 = y
    · simp [h1, hy]
    · simp [h1]

namespace LAppNormLowAux

private def phiY (t : Fin P.L) (v₀ : TC.Dat k) :
    Matrix (RefEnvYCfg P k κ) (LC.Ref k × LowEnv P k κ) ℂ :=
  fun a b =>
    if a.2.1 = b.1 ∧ ∃ j : TC.Dat k,
        b.2 t = some (slotLab P t (.tagP j a.1)) ∧
        a.2.2 = Function.update b.2 t (some (slotLab P t (.tagP j v₀)))
    then 1 else 0

private theorem phiY_mul_apply (t : Fin P.L) (v₀ : TC.Dat k)
    (M : CMatrix (LC.Ref k × LowEnv P k κ))
    (y₁ : TC.Dat k) (r₁ : LC.Ref k) (e₁ : LowEnv P k κ) (j₁ : TC.Dat k)
    (he₁ : e₁ t = some (slotLab P t (.tagP j₁ y₁)))
    (q₂ : LC.Ref k × LowEnv P k κ) :
    ((phiY (k := k) (κ := κ) P t v₀) * M)
      (y₁, r₁, Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀)))) q₂ =
      M (r₁, e₁) q₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single e₁]
    · simp only [phiY, ite_mul, one_mul, zero_mul]
      rw [if_pos ⟨trivial, j₁, he₁, rfl⟩]
    · intro e _ hne
      simp only [phiY, ite_mul, one_mul, zero_mul]
      rw [if_neg]
      rintro ⟨_, j, het, heq⟩
      have hj : j₁ = j := by
        have ht := congrFun heq t
        simp only [Function.update_self, Option.some.injEq] at ht
        exact (LC.Lab1.tagP.inj (slotLab_injective P t ht)).1
      subst hj
      apply hne
      funext i
      by_cases hi : i = t
      · subst hi; rw [het, he₁]
      · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
    · intro h; exact absurd (Finset.mem_univ e₁) h
  · intro r _ hne
    exact Finset.sum_eq_zero fun e _ => by
      simp [phiY, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ r₁) h

private theorem mul_phiY_apply (t : Fin P.L) (v₀ : TC.Dat k)
    (N : CMatrix (RefEnvYCfg P k κ))
    (q₁ : RefEnvYCfg P k κ)
    (y₂ : TC.Dat k) (r₂ : LC.Ref k) (e₂ : LowEnv P k κ) (j₂ : TC.Dat k)
    (he₂ : e₂ t = some (slotLab P t (.tagP j₂ y₂))) :
    (N * (phiY (k := k) (κ := κ) P t v₀)) q₁ (r₂, e₂) =
      N q₁ (y₂, r₂, Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀)))) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y₂]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single (Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀))))]
      · simp only [phiY, mul_ite, mul_one, mul_zero]
        rw [if_pos ⟨trivial, j₂, he₂, rfl⟩]
      · intro e _ hne
        simp only [phiY, mul_ite, mul_one, mul_zero]
        rw [if_neg]
        rintro ⟨_, j, het, heq⟩
        rw [he₂, Option.some.injEq] at het
        have hj : j₂ = j := (LC.Lab1.tagP.inj (slotLab_injective P t het)).1
        subst hj; exact hne heq
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hne
      exact Finset.sum_eq_zero fun e _ => by simp [phiY, hne]
    · intro h; exact absurd (Finset.mem_univ r₂) h
  · intro y _ hne
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun e _ => by
      simp only [phiY, mul_ite, mul_one, mul_zero]
      rw [if_neg]
      rintro ⟨_, j, het, _⟩
      rw [he₂, Option.some.injEq] at het
      exact hne (LC.Lab1.tagP.inj (slotLab_injective P t het)).2.symm
  · intro h; exact absurd (Finset.mem_univ y₂) h

private theorem phiY_mul_tagPProjEnv (t : Fin P.L) (v₀ : TC.Dat k) (j : Fin P.L) :
    phiY P t v₀ * tagPProjEnv P k κ j = tagPProjRefEnvY P k κ j * phiY P t v₀ := by
  ext ⟨y₁, r₁, e₁⟩ ⟨r₂, e₂⟩
  simp only [tagPProjEnv, tagPProjRefEnvY, Matrix.mul_diagonal]
  have hdiag : (1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.diagonal (fun q : LC.Ref k × LowEnv P k κ =>
      if isSlotTagP P j (q.2 j) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun q : RefEnvYCfg P k κ => if isSlotTagP P j (q.2.2 j) then (1 : ℂ) else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.ext_iff]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [hdiag, Matrix.diagonal_mul]
  simp only [phiY]
  by_cases hp : r₁ = r₂ ∧ ∃ j₀ : TC.Dat k,
      e₂ t = some (slotLab P t (.tagP j₀ y₁)) ∧
      e₁ = Function.update e₂ t (some (slotLab P t (.tagP j₀ v₀)))
  · rw [if_pos hp]
    rcases hp with ⟨_, j₀, het, heq⟩
    have htag : isSlotTagP P j (e₂ j) = isSlotTagP P j (e₁ j) := by
      by_cases hjt : j = t
      · subst hjt; rw [heq, Function.update_self, het]
        cases hpat : P.pattern j <;> simp [isSlotTagP, slotLab, hpat, isTagPLab]
      · rw [heq, Function.update_of_ne hjt]
    rw [htag]; ring
  · rw [if_neg hp]; simp

private theorem phiY_mul_tagCProjEnv (t : Fin P.L) (v₀ : TC.Dat k) (j : Fin P.L) :
    phiY P t v₀ * tagCProjEnv P k κ j = tagCProjRefEnvY P k κ j * phiY P t v₀ := by
  ext ⟨y₁, r₁, e₁⟩ ⟨r₂, e₂⟩
  simp only [tagCProjEnv, tagCProjRefEnvY, Matrix.mul_diagonal]
  have hdiag : (1 : CMatrix (TC.Dat k)) ⊗ₖ Matrix.diagonal (fun q : LC.Ref k × LowEnv P k κ =>
      if isSlotTagC P j (q.2 j) then (1 : ℂ) else 0) =
      Matrix.diagonal (fun q : RefEnvYCfg P k κ => if isSlotTagC P j (q.2.2 j) then (1 : ℂ) else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.ext_iff]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [hdiag, Matrix.diagonal_mul]
  simp only [phiY]
  by_cases hp : r₁ = r₂ ∧ ∃ j₀ : TC.Dat k,
      e₂ t = some (slotLab P t (.tagP j₀ y₁)) ∧
      e₁ = Function.update e₂ t (some (slotLab P t (.tagP j₀ v₀)))
  · rw [if_pos hp]
    rcases hp with ⟨_, j₀, het, heq⟩
    have htag : isSlotTagC P j (e₂ j) = isSlotTagC P j (e₁ j) := by
      by_cases hjt : j = t
      · subst hjt; rw [heq, Function.update_self, het]
        cases hpat : P.pattern j <;> simp [isSlotTagC, slotLab, hpat, isTagCLab]
      · rw [heq, Function.update_of_ne hjt]
    rw [htag]; ring
  · rw [if_neg hp]; simp

private theorem tagPProjRefEnvY_mul_phiY (t : Fin P.L) (v₀ : TC.Dat k) :
    tagPProjRefEnvY P k κ t * phiY P t v₀ = phiY P t v₀ := by
  ext ⟨y₁, r₁, e₁⟩ ⟨r₂, e₂⟩
  have hdiag : tagPProjRefEnvY P k κ t =
      Matrix.diagonal (fun q : RefEnvYCfg P k κ => if isSlotTagP P t (q.2.2 t) then (1 : ℂ) else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [tagPProjRefEnvY, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.ext_iff]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [hdiag, Matrix.diagonal_mul]
  simp only [phiY]
  by_cases h2 : r₁ = r₂ ∧ ∃ j₀ : TC.Dat k,
      e₂ t = some (slotLab P t (.tagP j₀ y₁)) ∧
      e₁ = Function.update e₂ t (some (slotLab P t (.tagP j₀ v₀)))
  · rw [if_pos h2]
    rcases h2 with ⟨_, j₀, _, heq⟩
    rw [if_pos]
    · exact one_mul 1
    · rw [heq, Function.update_self]
      cases hpat : P.pattern t <;> simp [isSlotTagP, slotLab, hpat, isTagPLab]
  · rw [if_neg h2, mul_zero]

private theorem phiY_mul_op1_slotOut_self (t : Fin P.L) (v₀ : TC.Dat k) (A : CMatrix (TC.Dat k)) :
    phiY P t v₀ * (refEnvRegs P.L k κ).op1 (Oreg t) A =
      (refEnvYRegs P k κ).op1 .out A * phiY P t v₀ := by
  have hgP : ∀ (j v : TC.Dat k),
      (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get
        (slotLab P t (.tagP j v)) = some v := fun j v => by
    cases hp : P.pattern t <;> simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
  have hsP : ∀ (j v v' : TC.Dat k),
      (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
        (slotLab P t (.tagP j v)) v' = slotLab P t (.tagP j v') := fun j v v' => by
    cases hp : P.pattern t <;> simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
  ext ⟨y₁, r₁, e₁⟩ ⟨r₂, e₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]; arg 2; ext y'; rw [Fintype.sum_prod_type]
  have hRHS : ∑ y', ∑ r', ∑ e',
      (refEnvYRegs P k κ).op1 .out A (y₁, r₁, e₁) (y', r', e') * phiY P t v₀ (y', r', e') (r₂, e₂) =
      ∑ y' : TC.Dat k, A y₁ y' * phiY P t v₀ (y', r₁, e₁) (r₂, e₂) := by
    rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single e₁]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro e' _ hne; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hRHS]
  by_cases h1 : r₁ = r₂ ∧ ∃ j : TC.Dat k, e₁ t = some (slotLab P t (.tagP j v₀))
  · rcases h1 with ⟨rfl, j, he1t⟩
    have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
          (refEnvRegs P.L k κ).op1 (Oreg t) A (r', e') (r₁, e₂) =
        (refEnvRegs P.L k κ).op1 (Oreg t) A
          (r₁, Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) (r₁, e₂) := by
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single (Function.update e₁ t (some (slotLab P t (.tagP j y₁))))]
        · have hp : phiY P t v₀ (y₁, r₁, e₁)
              (r₁, Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) = 1 := by
            simp only [phiY]
            rw [if_pos ⟨trivial, j, Function.update_self .., by
              rw [Function.update_idem, ← he1t, Function.update_eq_self]⟩]
          rw [hp, one_mul]
        · intro e' _ hne
          have h0 : phiY P t v₀ (y₁, r₁, e₁) (r₁, e') = 0 := by
            simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
            have hj : j = j' := by
              have := congrFun heq t; rw [he1t, Function.update_self, Option.some.injEq] at this
              exact (LC.Lab1.tagP.inj (slotLab_injective P t this)).1
            subst hj; apply hne; funext i
            by_cases hi : i = t
            · subst hi; simp [het']
            · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by
          simp [phiY, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, refEnvRegs, TC.Regs.refEnv_op1_slotOut]
    have hgPo : ∀ (j v : TC.Dat k),
        (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get
          (some (slotLab P t (.tagP j v))) = some v := fun j v => by
      simp [TC.Lens.option, hgP]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, TC.Lens.op_apply,
      TC.Lens.link, TC.slotOutLens, TC.Lens.pi, Function.update_self, hgPo, hsP]
    cases hget2 : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₂ t) with
    | none =>
      simp only [Option.elim_none]
      symm; refine Finset.sum_eq_zero fun y' _ => ?_
      have h0 : phiY P t v₀ (y', r₁, e₁) (r₁, e₂) = 0 := by
        simp only [phiY]; rw [if_neg]; rintro ⟨_, j', he2t, _⟩
        rw [he2t, hgPo] at hget2; cases hget2
      simp [h0]
    | some y₂ =>
      simp only [Option.elim_some, Function.update_idem]
      have hset_eq : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set
          (some (slotLab P t (.tagP j y₁))) y₂ = some (slotLab P t (.tagP j y₂)) := by
        simp [TC.Lens.option, hsP]
      rw [hset_eq]
      by_cases he2eq : Function.update e₁ t (some (slotLab P t (.tagP j y₂))) = e₂
      · rw [if_pos he2eq, Option.elim_some]
        rw [Finset.sum_eq_single y₂]
        · have hp : phiY P t v₀ (y₂, r₁, e₁) (r₁, e₂) = 1 := by
            simp only [phiY]
            rw [if_pos ⟨trivial, j, by rw [← he2eq, Function.update_self], by
              rw [← he2eq, Function.update_idem, ← he1t, Function.update_eq_self]⟩]
          rw [hp, mul_one]
        · intro y' _ hne
          have h0 : phiY P t v₀ (y', r₁, e₁) (r₁, e₂) = 0 := by
            simp only [phiY]; rw [if_neg]; rintro ⟨_, j', he2t, _⟩
            have : e₂ t = some (slotLab P t (.tagP j y₂)) := by rw [← he2eq, Function.update_self]
            rw [this, Option.some.injEq] at he2t
            exact hne (LC.Lab1.tagP.inj (slotLab_injective P t he2t)).2.symm
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg he2eq, Option.elim_none]
        symm; refine Finset.sum_eq_zero fun y' _ => ?_
        have h0 : phiY P t v₀ (y', r₁, e₁) (r₁, e₂) = 0 := by
          simp only [phiY]; rw [if_neg]; rintro ⟨_, j', he2t, heq1⟩
          have hj : j = j' := by
            have := congrFun heq1 t; rw [he1t, Function.update_self, Option.some.injEq] at this
            exact (LC.Lab1.tagP.inj (slotLab_injective P t this)).1
          subst hj
          have hy' : y' = y₂ := by
            have := hget2; rw [he2t, hgPo, Option.some.injEq] at this; exact this
          subst hy'
          apply he2eq; funext i
          by_cases hi : i = t
          · subst hi; simp [he2t]
          · have := congrFun heq1 i; simpa [Function.update_of_ne hi] using this
        rw [h0, mul_zero]
  · have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
          (refEnvRegs P.L k κ).op1 (Oreg t) A (r', e') (r₂, e₂) = 0 := by
      by_cases hr : r₁ = r₂
      · subst hr
        have hnot : ∀ j : TC.Dat k, e₁ t ≠ some (slotLab P t (.tagP j v₀)) :=
          fun j hj => h1 ⟨rfl, j, hj⟩
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
        have h0 : phiY P t v₀ (y₁, r₁, e₁) (r', e') = 0 := by
          simp only [phiY]; rw [if_neg]; rintro ⟨_, j, _, heq⟩
          exact hnot j (by rw [heq, Function.update_self])
        rw [h0, zero_mul]
      · refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
        by_cases hrr : r₁ = r'
        · subst hrr
          have h0 : (refEnvRegs P.L k κ).op1 (Oreg t) A (r₁, e') (r₂, e₂) = 0 := by
            rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hr]
          rw [h0, mul_zero]
        · simp [phiY, hrr]
    have hR : ∑ y' : TC.Dat k, A y₁ y' * phiY P t v₀ (y', r₁, e₁) (r₂, e₂) = 0 :=
      Finset.sum_eq_zero fun y' _ => by
        have h0 : phiY P t v₀ (y', r₁, e₁) (r₂, e₂) = 0 := by
          simp only [phiY]; rw [if_neg]; rintro ⟨hr, j, _, heq⟩
          exact h1 ⟨hr, j, by rw [heq, Function.update_self]⟩
        rw [h0, mul_zero]
    rw [hL, hR]

private theorem phiY_mul_op1_ne (t : Fin P.L) (v₀ : TC.Dat k) {a : TC.Addr P.L}
    (ha_out : a ≠ .out) (ha : a ≠ Oreg t) (A : CMatrix (TC.Dat k)) :
    phiY P t v₀ * (refEnvRegs P.L k κ).op1 a A =
      (refEnvYRegs P k κ).op1 a A * phiY P t v₀ := by
  have hY : (refEnvYRegs P k κ).op1 a A =
      (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A :=
    TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha_out A
  rw [hY]
  ext ⟨y₁, r₁, e₁⟩ ⟨r₂, e₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]; arg 2; ext y'; rw [Fintype.sum_prod_type]
  have hR_simp : ∑ y', ∑ r', ∑ e',
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A) (y₁, r₁, e₁) (y', r', e') *
        phiY P t v₀ (y', r', e') (r₂, e₂) =
      ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 a A (r₁, e₁) (r', e') *
        phiY P t v₀ (y₁, r', e') (r₂, e₂) := by
    rw [Finset.sum_eq_single y₁]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro y' _ hne; exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR_simp]
  cases a with
  | out => exact absurd rfl ha_out
  | ref =>
    have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
          (refEnvRegs P.L k κ).op1 .ref A (r', e') (r₂, e₂) =
        phiY P t v₀ (y₁, r₁, e₁) (r₁, e₂) *
          (refEnvRegs P.L k κ).op1 .ref A (r₁, e₂) (r₂, e₂) := by
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single e₂]
        · intro e' _ hne
          have h0 : (refEnvRegs P.L k κ).op1 .ref A (r₁, e') (r₂, e₂) = 0 := by
            rw [refEnvRegs, TC.Regs.refEnv_op1_ref]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hne]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 .ref A (r₁, e₁) (r', e') *
          phiY P t v₀ (y₁, r', e') (r₂, e₂) =
        (refEnvRegs P.L k κ).op1 .ref A (r₁, e₁) (r₂, e₁) *
          phiY P t v₀ (y₁, r₂, e₁) (r₂, e₂) := by
      rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single e₁]
        · intro e' _ hne
          have h0 : (refEnvRegs P.L k κ).op1 .ref A (r₁, e₁) (r₂, e') = 0 := by
            rw [refEnvRegs, TC.Regs.refEnv_op1_ref]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hne]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    have hval : (refEnvRegs P.L k κ).op1 .ref A (r₁, e₂) (r₂, e₂) =
        (refEnvRegs P.L k κ).op1 .ref A (r₁, e₁) (r₂, e₁) := by
      rw [refEnvRegs, TC.Regs.refEnv_op1_ref]
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hval, mul_comm]
    congr 1; simp [phiY]
  | slotOut s =>
    have hst : s ≠ t := fun h => ha (by subst h; rfl)
    have hpres : ∀ (ea eb : LowEnv P k κ),
        (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link ea eb ≠ none → ea t = eb t := by
      intro ea eb hne
      simp only [TC.Lens.link, TC.slotOutLens, TC.Lens.pi] at hne
      cases h1 : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (ea s) with
      | none => simp [h1] at hne
      | some u =>
        cases h2 : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (eb s) with
        | none => simp [h1, h2] at hne
        | some v =>
          simp only [h1, h2, Option.bind_some] at hne
          split_ifs at hne with heq
          · have := congrFun heq t; simpa [Function.update_of_ne hst.symm] using this
          · exact absurd rfl hne
    have hinv : ∀ (ea eb : LowEnv P k κ) (x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
        ea t = eb t →
        (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link
            (Function.update ea t x) (Function.update eb t x) =
          (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link ea eb := by
      intro ea eb x hteq
      simp only [TC.Lens.link, TC.slotOutLens, TC.Lens.pi, Function.update_of_ne hst]
      cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (ea s) <;>
        cases (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (eb s) <;>
        try rfl
      rename_i u v; simp only [Option.bind_some]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h; funext i
        by_cases hit : i = t
        · subst hit; simpa [Function.update_of_ne hst.symm] using hteq
        · by_cases his : i = s
          · subst his; have := congrFun h i; simpa [Function.update_self, Function.update_of_ne hst] using this
          · have := congrFun h i; simpa [Function.update_of_ne hit, Function.update_of_ne his] using this
      · intro h; funext i
        by_cases hit : i = t
        · subst hit; simp [Function.update_of_ne hst.symm]
        · by_cases his : i = s
          · subst his; have := congrFun h i; simpa [Function.update_self, Function.update_of_ne hst] using this
          · have := congrFun h i; simpa [Function.update_of_ne hit, Function.update_of_ne his] using this
    by_cases h1 : r₁ = r₂ ∧ ∃ j : TC.Dat k, e₁ t = some (slotLab P t (.tagP j v₀)) ∧
        e₂ t = some (slotLab P t (.tagP j y₁))
    · rcases h1 with ⟨rfl, j, he1t, he2t⟩
      have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
            (refEnvRegs P.L k κ).op1 (Oreg s) A (r', e') (r₁, e₂) =
          (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
            (Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) e₂ := by
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single (Function.update e₁ t (some (slotLab P t (.tagP j y₁))))]
          · have hp : phiY P t v₀ (y₁, r₁, e₁)
                (r₁, Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) = 1 := by
              simp only [phiY]; rw [if_pos ⟨trivial, j, Function.update_self .., by
                rw [Function.update_idem, ← he1t, Function.update_eq_self]⟩]
            rw [hp, one_mul, refEnvRegs, TC.Regs.refEnv_op1_slotOut]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
          · intro e' _ hne
            have h0 : phiY P t v₀ (y₁, r₁, e₁) (r₁, e') = 0 := by
              simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
              have hj : j = j' := by
                have := congrFun heq t; rw [he1t, Function.update_self, Option.some.injEq] at this
                exact (LC.Lab1.tagP.inj (slotLab_injective P t this)).1
              subst hj; apply hne; funext i
              by_cases hi : i = t
              · subst hi; simp [het']
              · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Oreg s) A (r₁, e₁) (r', e') *
            phiY P t v₀ (y₁, r', e') (r₁, e₂) =
          (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
            e₁ (Function.update e₂ t (some (slotLab P t (.tagP j v₀)))) := by
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single (Function.update e₂ t (some (slotLab P t (.tagP j v₀))))]
          · have hp : phiY P t v₀ (y₁, r₁, Function.update e₂ t (some (slotLab P t (.tagP j v₀))))
                (r₁, e₂) = 1 := by
              simp only [phiY]; rw [if_pos ⟨trivial, j, he2t, rfl⟩]
            rw [hp, mul_one, refEnvRegs, TC.Regs.refEnv_op1_slotOut]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
          · intro e' _ hne
            have h0 : phiY P t v₀ (y₁, r₁, e') (r₁, e₂) = 0 := by
              simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
              have hj : j = j' := by
                rw [he2t, Option.some.injEq] at het'
                exact (LC.Lab1.tagP.inj (slotLab_injective P t het')).1
              subst hj; exact hne heq
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR, TC.Lens.op_apply, TC.Lens.op_apply]
      have htmp := hinv e₁ (Function.update e₂ t (some (slotLab P t (.tagP j v₀))))
        (some (slotLab P t (.tagP j y₁))) (by rw [he1t, Function.update_self])
      rw [Function.update_idem, show Function.update e₂ t (some (slotLab P t (.tagP j y₁))) = e₂ by
        rw [← he2t, Function.update_eq_self]] at htmp
      rw [htmp]
    · have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
            (refEnvRegs P.L k κ).op1 (Oreg s) A (r', e') (r₂, e₂) = 0 :=
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
          by_cases hrr : r₁ = r' ∧ r' = r₂
          · rcases hrr with ⟨rfl, rfl⟩
            by_cases hp : ∃ j, e' t = some (slotLab P t (.tagP j y₁)) ∧
                e₁ = Function.update e' t (some (slotLab P t (.tagP j v₀)))
            · rcases hp with ⟨j, he't, he1eq⟩
              have h0 : (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e' e₂ = none := by
                by_contra hne
                exact h1 ⟨rfl, j, by rw [he1eq, Function.update_self], (hpres e' e₂ hne).symm.trans he't⟩
              rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
            · simp [phiY, hp]
          · by_cases h1r : r₁ = r'
            · have h2r : r' ≠ r₂ := fun h => hrr ⟨h1r, h⟩
              rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2r]
            · simp [phiY, h1r]
      have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Oreg s) A (r₁, e₁) (r', e') *
            phiY P t v₀ (y₁, r', e') (r₂, e₂) = 0 :=
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
          by_cases hrr : r₁ = r' ∧ r' = r₂
          · rcases hrr with ⟨rfl, rfl⟩
            by_cases hp : ∃ j, e₂ t = some (slotLab P t (.tagP j y₁)) ∧
                e' = Function.update e₂ t (some (slotLab P t (.tagP j v₀)))
            · rcases hp with ⟨j, he2t, he'eq⟩
              have h0 : (TC.slotOutLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e₁ e' = none := by
                by_contra hne
                exact h1 ⟨rfl, j, (hpres e₁ e' hne).trans (by rw [he'eq, Function.update_self]), he2t⟩
              rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
            · simp [phiY, hp]
          · by_cases h2r : r' = r₂
            · have h1r : r₁ ≠ r' := fun h => hrr ⟨h, h2r⟩
              rw [refEnvRegs, TC.Regs.refEnv_op1_slotOut]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1r]
            · simp [phiY, h2r]
      rw [hL, hR]
  | slotIn s =>
    by_cases hst : s = t
    · subst hst
      have hgI : ∀ (j v : TC.Dat k),
          (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get (slotLab P s (.tagP j v)) = some j := fun j v => by
        cases hp : P.pattern s <;> simp [slotLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
      have hsI : ∀ (j v j' : TC.Dat k),
          (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set (slotLab P s (.tagP j v)) j' =
            slotLab P s (.tagP j' v) := fun j v j' => by
        cases hp : P.pattern s <;> simp [slotLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
      have hgIo : ∀ (j v : TC.Dat k),
          (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get
            (some (slotLab P s (.tagP j v))) = some j := fun j v => by
        simp [TC.Lens.option, hgI]
      have hsIo : ∀ (j v j' : TC.Dat k),
          (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set
            (some (slotLab P s (.tagP j v))) j' = some (slotLab P s (.tagP j' v)) := fun j v j' => by
        simp [TC.Lens.option, hsI]
      by_cases h1 : r₁ = r₂ ∧ ∃ j₁ j₂ : TC.Dat k,
          e₁ s = some (slotLab P s (.tagP j₁ v₀)) ∧ e₂ s = some (slotLab P s (.tagP j₂ y₁))
      · rcases h1 with ⟨rfl, j₁, j₂, he1s, he2s⟩
        have hL : ∑ r', ∑ e', phiY P s v₀ (y₁, r₁, e₁) (r', e') *
              (refEnvRegs P.L k κ).op1 (Ireg s) A (r', e') (r₁, e₂) =
            (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
              (Function.update e₁ s (some (slotLab P s (.tagP j₁ y₁)))) e₂ := by
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single (Function.update e₁ s (some (slotLab P s (.tagP j₁ y₁))))]
            · have hp : phiY P s v₀ (y₁, r₁, e₁)
                  (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ y₁)))) = 1 := by
                simp only [phiY]; rw [if_pos ⟨trivial, j₁, Function.update_self .., by
                  rw [Function.update_idem, ← he1s, Function.update_eq_self]⟩]
              rw [hp, one_mul, refEnvRegs, TC.Regs.refEnv_op1_slotIn]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
            · intro e' _ hne
              have h0 : phiY P s v₀ (y₁, r₁, e₁) (r₁, e') = 0 := by
                simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
                have hj : j₁ = j' := by
                  have := congrFun heq s; rw [he1s, Function.update_self, Option.some.injEq] at this
                  exact (LC.Lab1.tagP.inj (slotLab_injective P s this)).1
                subst hj; apply hne; funext i
                by_cases hi : i = s
                · subst hi; simp [het']
                · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Ireg s) A (r₁, e₁) (r', e') *
              phiY P s v₀ (y₁, r', e') (r₁, e₂) =
            (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
              e₁ (Function.update e₂ s (some (slotLab P s (.tagP j₂ v₀)))) := by
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single (Function.update e₂ s (some (slotLab P s (.tagP j₂ v₀))))]
            · have hp : phiY P s v₀ (y₁, r₁, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₀))))
                  (r₁, e₂) = 1 := by
                simp only [phiY]; rw [if_pos ⟨trivial, j₂, he2s, rfl⟩]
              rw [hp, mul_one, refEnvRegs, TC.Regs.refEnv_op1_slotIn]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
            · intro e' _ hne
              have h0 : phiY P s v₀ (y₁, r₁, e') (r₁, e₂) = 0 := by
                simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
                have hj : j₂ = j' := by
                  rw [he2s, Option.some.injEq] at het'
                  exact (LC.Lab1.tagP.inj (slotLab_injective P s het')).1
                subst hj; exact hne heq
              rw [h0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR, TC.Lens.op_apply, TC.Lens.op_apply]
        simp only [TC.Lens.link, TC.slotInLens, TC.Lens.pi, Function.update_self, he1s, he2s,
          Option.bind_some, hgIo, hsIo, Function.update_idem]
        refine congrArg (fun o : Option (TC.Dat k × TC.Dat k) => o.elim 0 fun p => A p.1 p.2)
          (if_congr ?_ rfl rfl)
        constructor
        · intro heq; funext i
          by_cases hi : i = s
          · subst hi; simp
          · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
        · intro heq; funext i
          by_cases hi : i = s
          · subst hi; simp [he2s]
          · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
      · have hL : ∑ r', ∑ e', phiY P s v₀ (y₁, r₁, e₁) (r', e') *
              (refEnvRegs P.L k κ).op1 (Ireg s) A (r', e') (r₂, e₂) = 0 :=
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
            by_cases hrr : r₁ = r' ∧ r' = r₂
            · rcases hrr with ⟨rfl, rfl⟩
              by_cases hp : ∃ j₁, e' s = some (slotLab P s (.tagP j₁ y₁)) ∧
                  e₁ = Function.update e' s (some (slotLab P s (.tagP j₁ v₀)))
              · rcases hp with ⟨j₁, he's, he1eq⟩
                have h0 : (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e' e₂ = none := by
                  simp only [TC.Lens.link, TC.slotInLens, TC.Lens.pi, he's, Option.bind_some, hgIo, hsIo]
                  cases hget2 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₂ s) with
                  | none => simp
                  | some j₂ =>
                    simp only [Option.bind_some]; rw [if_neg]; intro heq
                    have he2s : e₂ s = some (slotLab P s (.tagP j₂ y₁)) := by
                      have := congrFun heq s; simpa [Function.update_self] using this.symm
                    exact h1 ⟨rfl, j₁, j₂, by rw [he1eq, Function.update_self], he2s⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
              · simp [phiY, hp]
            · by_cases h1r : r₁ = r'
              · have h2r : r' ≠ r₂ := fun h => hrr ⟨h1r, h⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2r]
              · simp [phiY, h1r]
        have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Ireg s) A (r₁, e₁) (r', e') *
              phiY P s v₀ (y₁, r', e') (r₂, e₂) = 0 :=
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
            by_cases hrr : r₁ = r' ∧ r' = r₂
            · rcases hrr with ⟨rfl, rfl⟩
              by_cases hp : ∃ j₂, e₂ s = some (slotLab P s (.tagP j₂ y₁)) ∧
                  e' = Function.update e₂ s (some (slotLab P s (.tagP j₂ v₀)))
              · rcases hp with ⟨j₂, he2s, he'eq⟩
                have h0 : (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e₁ e' = none := by
                  simp only [TC.Lens.link, TC.slotInLens, TC.Lens.pi, he'eq, Function.update_self,
                    Option.bind_some, hgIo]
                  cases hget1 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e₁ s) with
                  | none => simp
                  | some j₁ =>
                    simp only [Option.bind_some]; rw [if_neg]; intro heq
                    cases he1s : e₁ s with
                    | none => rw [he1s] at hget1; cases hget1
                    | some l =>
                      have hset_t := congrFun heq s
                      rw [Function.update_self, Function.update_self, he1s] at hset_t
                      simp only [TC.Lens.option, Option.map_some, Option.some.injEq] at hset_t
                      have hP_e1 : isSlotTagP P s (e₁ s) = true := by
                        rw [he1s]
                        cases hpat : P.pattern s <;> simp only [slotLab, hpat, isSlotTagP, isTagPLab] at hset_t ⊢
                        · cases l with
                          | inr _ => simp [TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens] at hset_t
                          | inl l' =>
                            cases l' <;> simp [TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens] at hset_t ⊢
                        · cases l with
                          | inl _ => simp [TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens] at hset_t
                          | inr l' =>
                            cases l' <;> simp [TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens] at hset_t ⊢
                      obtain ⟨j₁', v₁', he1eq⟩ := (isSlotTagP_eq_true_iff P s (e₁ s)).mp hP_e1
                      have hll : l = slotLab P s (.tagP j₁' v₁') := Option.some.inj (he1s.symm.trans he1eq)
                      rw [hll] at hset_t
                      have hv1 : v₁' = v₀ := by
                        rw [hsI] at hset_t
                        exact (LC.Lab1.tagP.inj (slotLab_injective P s hset_t)).2
                      subst hv1
                      exact h1 ⟨rfl, j₁', j₂, he1eq, he2s⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
              · simp [phiY, hp]
            · by_cases h2r : r' = r₂
              · have h1r : r₁ ≠ r' := fun h => hrr ⟨h, h2r⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1r]
              · simp [phiY, h2r]
        rw [hL, hR]
    · have hpres : ∀ (ea eb : LowEnv P k κ),
          (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link ea eb ≠ none → ea t = eb t := by
        intro ea eb hne
        simp only [TC.Lens.link, TC.slotInLens, TC.Lens.pi] at hne
        cases h1 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (ea s) with
        | none => simp [h1] at hne
        | some u =>
          cases h2 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (eb s) with
          | none => simp [h1, h2] at hne
          | some v =>
            simp only [h1, h2, Option.bind_some] at hne
            split_ifs at hne with heq
            · have := congrFun heq t; simpa [Function.update_of_ne (Ne.symm hst)] using this
            · exact absurd rfl hne
      have hinv : ∀ (ea eb : LowEnv P k κ) (x : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
          ea t = eb t →
          (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link
              (Function.update ea t x) (Function.update eb t x) =
            (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link ea eb := by
        intro ea eb x hteq
        simp only [TC.Lens.link, TC.slotInLens, TC.Lens.pi, Function.update_of_ne hst]
        cases (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (ea s) <;>
          cases (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (eb s) <;>
          try rfl
        rename_i u v; simp only [Option.bind_some]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h; funext i
          by_cases hit : i = t
          · subst hit; simpa [Function.update_of_ne (Ne.symm hst)] using hteq
          · by_cases his : i = s
            · subst his; have := congrFun h i; simpa [Function.update_self, Function.update_of_ne hst] using this
            · have := congrFun h i; simpa [Function.update_of_ne hit, Function.update_of_ne his] using this
        · intro h; funext i
          by_cases hit : i = t
          · subst hit; simp [Function.update_of_ne (Ne.symm hst)]
          · by_cases his : i = s
            · subst his; have := congrFun h i; simpa [Function.update_self, Function.update_of_ne hst] using this
            · have := congrFun h i; simpa [Function.update_of_ne hit, Function.update_of_ne his] using this
      by_cases h1 : r₁ = r₂ ∧ ∃ j : TC.Dat k, e₁ t = some (slotLab P t (.tagP j v₀)) ∧
          e₂ t = some (slotLab P t (.tagP j y₁))
      · rcases h1 with ⟨rfl, j, he1t, he2t⟩
        have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
              (refEnvRegs P.L k κ).op1 (Ireg s) A (r', e') (r₁, e₂) =
            (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
              (Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) e₂ := by
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single (Function.update e₁ t (some (slotLab P t (.tagP j y₁))))]
            · have hp : phiY P t v₀ (y₁, r₁, e₁)
                  (r₁, Function.update e₁ t (some (slotLab P t (.tagP j y₁)))) = 1 := by
                simp only [phiY]; rw [if_pos ⟨trivial, j, Function.update_self .., by
                  rw [Function.update_idem, ← he1t, Function.update_eq_self]⟩]
              rw [hp, one_mul, refEnvRegs, TC.Regs.refEnv_op1_slotIn]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
            · intro e' _ hne
              have h0 : phiY P t v₀ (y₁, r₁, e₁) (r₁, e') = 0 := by
                simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
                have hj : j = j' := by
                  have := congrFun heq t; rw [he1t, Function.update_self, Option.some.injEq] at this
                  exact (LC.Lab1.tagP.inj (slotLab_injective P t this)).1
                subst hj; apply hne; funext i
                by_cases hi : i = t
                · subst hi; simp [het']
                · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Ireg s) A (r₁, e₁) (r', e') *
              phiY P t v₀ (y₁, r', e') (r₁, e₂) =
            (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).op A
              e₁ (Function.update e₂ t (some (slotLab P t (.tagP j v₀)))) := by
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single (Function.update e₂ t (some (slotLab P t (.tagP j v₀))))]
            · have hp : phiY P t v₀ (y₁, r₁, Function.update e₂ t (some (slotLab P t (.tagP j v₀))))
                  (r₁, e₂) = 1 := by
                simp only [phiY]; rw [if_pos ⟨trivial, j, he2t, rfl⟩]
              rw [hp, mul_one, refEnvRegs, TC.Regs.refEnv_op1_slotIn]
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
            · intro e' _ hne
              have h0 : phiY P t v₀ (y₁, r₁, e') (r₁, e₂) = 0 := by
                simp only [phiY]; rw [if_neg]; rintro ⟨_, j', het', heq⟩
                have hj : j = j' := by
                  rw [he2t, Option.some.injEq] at het'
                  exact (LC.Lab1.tagP.inj (slotLab_injective P t het')).1
                subst hj; exact hne heq
              rw [h0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [phiY, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR, TC.Lens.op_apply, TC.Lens.op_apply]
        have htmp := hinv e₁ (Function.update e₂ t (some (slotLab P t (.tagP j v₀))))
          (some (slotLab P t (.tagP j y₁))) (by rw [he1t, Function.update_self])
        rw [Function.update_idem, show Function.update e₂ t (some (slotLab P t (.tagP j y₁))) = e₂ by
          rw [← he2t, Function.update_eq_self]] at htmp
        rw [htmp]
      · have hL : ∑ r', ∑ e', phiY P t v₀ (y₁, r₁, e₁) (r', e') *
              (refEnvRegs P.L k κ).op1 (Ireg s) A (r', e') (r₂, e₂) = 0 :=
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
            by_cases hrr : r₁ = r' ∧ r' = r₂
            · rcases hrr with ⟨rfl, rfl⟩
              by_cases hp : ∃ j, e' t = some (slotLab P t (.tagP j y₁)) ∧
                  e₁ = Function.update e' t (some (slotLab P t (.tagP j v₀)))
              · rcases hp with ⟨j, he't, he1eq⟩
                have h0 : (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e' e₂ = none := by
                  by_contra hne
                  exact h1 ⟨rfl, j, by rw [he1eq, Function.update_self], (hpres e' e₂ hne).symm.trans he't⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
              · simp [phiY, hp]
            · by_cases h1r : r₁ = r'
              · have h2r : r' ≠ r₂ := fun h => hrr ⟨h1r, h⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2r]
              · simp [phiY, h1r]
        have hR : ∑ r', ∑ e', (refEnvRegs P.L k κ).op1 (Ireg s) A (r₁, e₁) (r', e') *
              phiY P t v₀ (y₁, r', e') (r₂, e₂) = 0 :=
          Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
            by_cases hrr : r₁ = r' ∧ r' = r₂
            · rcases hrr with ⟨rfl, rfl⟩
              by_cases hp : ∃ j, e₂ t = some (slotLab P t (.tagP j y₁)) ∧
                  e' = Function.update e₂ t (some (slotLab P t (.tagP j v₀)))
              · rcases hp with ⟨j, he2t, he'eq⟩
                have h0 : (TC.slotInLens (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k) s).link e₁ e' = none := by
                  by_contra hne
                  exact h1 ⟨rfl, j, (hpres e₁ e' hne).trans (by rw [he'eq, Function.update_self]), he2t⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply, h0]
              · simp [phiY, hp]
            · by_cases h2r : r' = r₂
              · have h1r : r₁ ≠ r' := fun h => hrr ⟨h, h2r⟩
                rw [refEnvRegs, TC.Regs.refEnv_op1_slotIn]
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1r]
              · simp [phiY, h2r]
        rw [hL, hR]

private theorem phiY_mul_bellAt_ne (t : Fin P.L) (v₀ : TC.Dat k) {a b : TC.Addr P.L}
    (hab : a ≠ b) (ha_out : a ≠ .out) (hb_out : b ≠ .out) (ha : a ≠ Oreg t) (hb : b ≠ Oreg t) :
    phiY P t v₀ * (refEnvRegs P.L k κ).bellAt a b =
      (refEnvYRegs P k κ).bellAt a b * phiY P t v₀ := by
  rw [bellAt_eq_sum_single (refEnvRegs P.L k κ) hab, bellAt_eq_sum_single (refEnvYRegs P k κ) hab,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg ((2 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_assoc, phiY_mul_op1_ne P t v₀ ha_out ha, Matrix.mul_assoc,
    phiY_mul_op1_ne P t v₀ hb_out hb, ← Matrix.mul_assoc]

private theorem phiY_mul_inv {t : Fin P.L} {v₀ : TC.Dat k}
    {A : CMatrix (LC.Ref k × LowEnv P k κ)} {B : CMatrix (RefEnvYCfg P k κ)}
    (h : phiY P t v₀ * A = B * phiY P t v₀) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    phiY P t v₀ * A⁻¹ = B⁻¹ * phiY P t v₀ := by
  let X : Matrix (RefEnvYCfg P k κ) (LC.Ref k × LowEnv P k κ) ℂ := phiY P t v₀
  have h' : X * A = B * X := h
  calc X * A⁻¹
      = (B⁻¹ * B) * (X * A⁻¹) := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (B * X) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (X * A) * A⁻¹ := by rw [← h']
    _ = B⁻¹ * X := by
        rw [Matrix.mul_assoc B⁻¹ (X * A) A⁻¹, Matrix.mul_assoc X A A⁻¹,
          Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

private theorem phiY_mul_KtEnv (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin P.L) (v₀ : TC.Dat k) :
    phiY P t v₀ * KtEnv P k κ π θ t =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ KtEnv P k κ π θ t) * phiY P t v₀ := by
  set S₁ : CMatrix (LC.Ref k × LowEnv P k κ) :=
    1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t),
      tagPProjEnv P k κ j * (refEnvRegs P.L k κ).bellAt .ref (Ireg j)
  set S₂ : CMatrix (RefEnvYCfg P k κ) := (1 : CMatrix (TC.Dat k)) ⊗ₖ S₁
  have hS₁_pd : S₁.PosDef := by
    refine LC.posDef_one_add_smul (Matrix.posSemidef_sum _ fun j _ => ?_) hθ
    exact weightL_posSemidef (refEnvRegs P.L k κ) (tagPProjEnv P k κ)
      (tagPProjEnv_isHermitian P) (tagPProjEnv_mul_self P) (tagPProjEnv_commute_op1 P) j
  have hS₂_pd : S₂.PosDef := Matrix.PosDef.one.kronecker hS₁_pd
  have hS₂_inv : S₂⁻¹ = (1 : CMatrix (TC.Dat k)) ⊗ₖ S₁⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show S₂ = (1 : CMatrix (TC.Dat k)) ⊗ₖ S₁ from rfl, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_nonsing_inv S₁ hS₁_pd.det_pos.ne'.isUnit,
      Matrix.one_kronecker_one]
  have hS₂_eq : S₂ = 1 + (θ : ℂ) • ∑ j ∈ (slotSet P π).filter (· < t),
      tagPProjRefEnvY P k κ j * (refEnvYRegs P k κ).bellAt .ref (Ireg j) := by
    ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
    have hbell : ∀ j, (refEnvYRegs P k κ).bellAt .ref (Ireg j) =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).bellAt .ref (Ireg j) := fun j => by
      have hop1 : ∀ (a : TC.Addr P.L) (ha : a ≠ .out) (A : CMatrix (TC.Dat k)),
          (refEnvYRegs P k κ).op1 a A = (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A :=
        fun a ha A => TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha A
      rw [bellAt_eq_sum_single (refEnvYRegs P k κ) (ref_ne_Ireg j),
        bellAt_eq_sum_single (refEnvRegs P.L k κ) (ref_ne_Ireg j)]
      simp_rw [hop1 .ref (by intro h; cases h), hop1 (Ireg j) (by intro h; cases h),
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Finset.mul_sum, mul_left_comm]
    have hsum : (1 : CMatrix (TC.Dat k)) ⊗ₖ
        ∑ j ∈ (slotSet P π).filter (· < t),
          tagPProjEnv P k κ j * (refEnvRegs P.L k κ).bellAt .ref (Ireg j) =
        ∑ j ∈ (slotSet P π).filter (· < t),
          tagPProjRefEnvY P k κ j * (refEnvYRegs P k κ).bellAt .ref (Ireg j) := by
      simp_rw [hbell, tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    simp only [S₂, S₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hsum,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y₁ = y₂ <;> simp [hy]
  have hinter : phiY P t v₀ * S₁ = S₂ * phiY P t v₀ := by
    rw [hS₂_eq]
    simp only [S₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, phiY_mul_tagPProjEnv, Matrix.mul_assoc,
      phiY_mul_bellAt_ne P t v₀ (ref_ne_Ireg j) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (Ireg_ne_Oreg j t),
      ← Matrix.mul_assoc]
  change phiY P t v₀ * S₁⁻¹ = ((1 : CMatrix (TC.Dat k)) ⊗ₖ S₁⁻¹) * phiY P t v₀
  rw [← hS₂_inv]
  exact phiY_mul_inv P hinter hS₁_pd.det_pos.ne'.isUnit hS₂_pd.det_pos.ne'.isUnit

private theorem phiY_mul_BtEnv (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k))
    (t : Fin P.L) (v₀ : TC.Dat k) :
    phiY P t v₀ * BtEnv P k κ π θ D₀ t =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * phiY P t v₀ := by
  have hop : ∀ A : CMatrix (TC.Dat k),
      phiY P t v₀ * (refEnvRegs P.L k κ).op1 .ref A =
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 .ref A) * phiY P t v₀ := fun A => by
    have h1 : (refEnvYRegs P k κ).op1 .ref A =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 .ref A :=
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h) A
    rw [← h1]
    exact phiY_mul_op1_ne P t v₀ (by intro h; cases h) (by intro h; cases h) A
  have hoph : phiY P t v₀ * ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ) * phiY P t v₀ := by
    rw [(refEnvRegs P.L k κ).op1_conjTranspose]; exact hop D₀ᴴ
  have hL : phiY P t v₀ * LtEnv P k κ t =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ LtEnv P k κ t) * phiY P t v₀ := by
    have hL' : (1 : CMatrix (TC.Dat k)) ⊗ₖ LtEnv P k κ t =
        tagPProjRefEnvY P k κ t * (refEnvYRegs P k κ).bellAt .ref (Ireg t) := by
      have hbell : (refEnvYRegs P k κ).bellAt .ref (Ireg t) =
          (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).bellAt .ref (Ireg t) := by
        have hop1 : ∀ (a : TC.Addr P.L) (ha : a ≠ .out) (A : CMatrix (TC.Dat k)),
            (refEnvYRegs P k κ).op1 a A = (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A :=
          fun a ha A => TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha A
        rw [bellAt_eq_sum_single (refEnvYRegs P k κ) (ref_ne_Ireg t),
          bellAt_eq_sum_single (refEnvRegs P.L k κ) (ref_ne_Ireg t)]
        simp_rw [hop1 .ref (by intro h; cases h), hop1 (Ireg t) (by intro h; cases h),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Finset.mul_sum, mul_left_comm]
      rw [hbell, tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
    rw [hL']
    change phiY P t v₀ * (tagPProjEnv P k κ t * (refEnvRegs P.L k κ).bellAt .ref (Ireg t)) = _
    rw [← Matrix.mul_assoc, phiY_mul_tagPProjEnv, Matrix.mul_assoc,
      phiY_mul_bellAt_ne P t v₀ (ref_ne_Ireg t) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (Ireg_ne_Oreg t t),
      ← Matrix.mul_assoc]
  have hK := phiY_mul_KtEnv (k := k) (κ := κ) P π hθ t v₀
  change phiY P t v₀ *
      (((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ * KtEnv P k κ π θ t * LtEnv P k κ t *
        KtEnv P k κ π θ t * (refEnvRegs P.L k κ).op1 .ref D₀) =
    ((1 : CMatrix (TC.Dat k)) ⊗ₖ
      (((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ * KtEnv P k κ π θ t * LtEnv P k κ t *
        KtEnv P k κ π θ t * (refEnvRegs P.L k κ).op1 .ref D₀)) * phiY P t v₀
  rw [show (1 : CMatrix (TC.Dat k)) ⊗ₖ
      (((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ * KtEnv P k κ π θ t * LtEnv P k κ t *
        KtEnv P k κ π θ t * (refEnvRegs P.L k κ).op1 .ref D₀) =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ KtEnv P k κ π θ t) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ LtEnv P k κ t) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ KtEnv P k κ π θ t) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 .ref D₀) by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hoph,
    Matrix.mul_assoc _ (phiY P t v₀), hK,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hL,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hK,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hop]
  simp only [Matrix.mul_assoc]

private theorem phiY_mul_RsEnv (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {s t : Fin P.L}
    (v₀ : TC.Dat k) :
    phiY P t v₀ * RsEnv P k κ π lam s =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) * phiY P t v₀ := by
  set R₁ := 1 + (lam : ℂ) • ∑ i ∈ (slotSet P (!π)).filter (· < s),
    tagCProjEnv P k κ i * (refEnvRegs P.L k κ).bellAt (Ireg s) (Ireg i)
  set R₂ := 1 + (lam : ℂ) • ∑ i ∈ (slotSet P (!π)).filter (· < s),
    tagCProjRefEnvY P k κ i * (refEnvYRegs P k κ).bellAt (Ireg s) (Ireg i)
  have hR₁_pd : R₁.PosDef :=
    LC.posDef_one_add_smul (retSumAt_posSemidef (refEnvRegs P.L k κ) (slotSet P (!π))
      (refEnvTagProjData P k κ) (Ireg s) s
      (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)) hlam
  have hR₂_pd : R₂.PosDef :=
    LC.posDef_one_add_smul (retSumAt_posSemidef (refEnvYRegs P k κ) (slotSet P (!π))
      (refEnvYTagProjData P k κ) (Ireg s) s
      (fun _ hi h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm)) hlam
  have h1 : (1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s =
      weightRAt (refEnvYRegs P k κ) (tagCProjRefEnvY P k κ) (slotSet P (!π)) (Ireg s) s lam := by
    have hop1 : ∀ (a : TC.Addr P.L) (ha : a ≠ .out) (A : CMatrix (TC.Dat k)),
        (refEnvYRegs P k κ).op1 a A = (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A :=
      fun a ha A => TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha A
    have hR2_eq : R₂ = (1 : CMatrix (TC.Dat k)) ⊗ₖ R₁ := by
      have hbell : ∀ i ∈ (slotSet P (!π)).filter (· < s),
          (refEnvYRegs P k κ).bellAt (Ireg s) (Ireg i) =
          (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).bellAt (Ireg s) (Ireg i) := fun i hi => by
        have hne : Ireg s ≠ Ireg i := fun h => (ne_of_lt (Finset.mem_filter.mp hi).2) (Ireg_injective h).symm
        rw [bellAt_eq_sum_single (refEnvYRegs P k κ) hne,
          bellAt_eq_sum_single (refEnvRegs P.L k κ) hne]
        simp_rw [hop1 (Ireg s) (by intro h; cases h), hop1 (Ireg i) (by intro h; cases h),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Finset.mul_sum, mul_left_comm]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have hsum : ∑ i ∈ (slotSet P (!π)).filter (· < s),
            tagCProjRefEnvY P k κ i * (refEnvYRegs P k κ).bellAt (Ireg s) (Ireg i) =
          (1 : CMatrix (TC.Dat k)) ⊗ₖ ∑ i ∈ (slotSet P (!π)).filter (· < s),
            tagCProjEnv P k κ i * (refEnvRegs P.L k κ).bellAt (Ireg s) (Ireg i) := by
        rw [Finset.sum_congr rfl fun i hi => by
          rw [hbell i hi, tagCProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one]]
        ext ⟨x₁, q₁⟩ ⟨x₂, q₂⟩
        simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
      simp only [R₁, R₂, hsum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a₁ = a₂ <;> simp [ha]
    have hR2_inv : R₂⁻¹ = (1 : CMatrix (TC.Dat k)) ⊗ₖ R₁⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hR2_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv R₁ hR₁_pd.det_pos.ne'.isUnit, Matrix.one_kronecker_one]
    change (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).ptAt (Ireg s) R₁⁻¹ =
      (refEnvYRegs P k κ).ptAt (Ireg s) R₂⁻¹
    rw [hR2_inv, (refEnvRegs P.L k κ).ptAt_apply, (refEnvYRegs P k κ).ptAt_apply]
    simp_rw [hop1 (Ireg s) (by intro h; cases h)]
    have hQ : 1 - (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Ireg s) 1 =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (1 - (refEnvRegs P.L k κ).op1 (Ireg s) 1) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂ <;> simp [ha, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hQ]
    simp_rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_add, Finset.mul_sum]
  rw [h1]
  have hinter : phiY P t v₀ * R₁ = R₂ * phiY P t v₀ := by
    simp only [R₁, R₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun i hi => ?_
    have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp hi).2
    rw [← Matrix.mul_assoc, phiY_mul_tagCProjEnv, Matrix.mul_assoc,
      phiY_mul_bellAt_ne P t v₀ (fun h => his (Ireg_injective h).symm)
        (by intro h; cases h) (by intro h; cases h)
        (Ireg_ne_Oreg s t) (Ireg_ne_Oreg i t),
      ← Matrix.mul_assoc]
  have hinv : phiY P t v₀ * R₁⁻¹ = R₂⁻¹ * phiY P t v₀ :=
    phiY_mul_inv P hinter hR₁_pd.det_pos.ne'.isUnit hR₂_pd.det_pos.ne'.isUnit
  change phiY P t v₀ * (refEnvRegs P.L k κ).ptAt (Ireg s) R₁⁻¹ =
    (refEnvYRegs P k κ).ptAt (Ireg s) R₂⁻¹ * phiY P t v₀
  rw [(refEnvRegs P.L k κ).ptAt_apply, (refEnvYRegs P k κ).ptAt_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hQ : phiY P t v₀ * (1 - (refEnvRegs P.L k κ).op1 (Ireg s) 1) =
      (1 - (refEnvYRegs P k κ).op1 (Ireg s) 1) * phiY P t v₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      phiY_mul_op1_ne P t v₀ (by intro h; cases h) (Ireg_ne_Oreg s t)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) ?_
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      phiY_mul_op1_ne P t v₀ (by intro h; cases h) (Ireg_ne_Oreg s t),
      Matrix.mul_assoc _ (phiY P t v₀), hinv, ← Matrix.mul_assoc _ _ (phiY P t v₀),
      Matrix.mul_assoc _ (phiY P t v₀),
      phiY_mul_op1_ne P t v₀ (by intro h; cases h) (Ireg_ne_Oreg s t)]
    simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc _ (phiY P t v₀), hinv,
      ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hQ]
    simp only [Matrix.mul_assoc]

private theorem phiY_mul_EstEnv (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) (v₀ : TC.Dat k) :
    phiY P t v₀ * EstEnv P k κ π lam E₀ s t = DsAux P k κ π lam E₀ s * phiY P t v₀ := by
  rw [DsAux_eq_Rs_bell_Rs P (k := k) (κ := κ)]
  have hE := phiY_mul_op1_slotOut_self (κ := κ) P t v₀ E₀
  have hEh : phiY P t v₀ * ((refEnvRegs P.L k κ).op1 (Oreg t) E₀)ᴴ =
      ((refEnvYRegs P k κ).op1 .out E₀)ᴴ * phiY P t v₀ := by
    rw [(refEnvRegs P.L k κ).op1_conjTranspose, (refEnvYRegs P k κ).op1_conjTranspose]
    exact phiY_mul_op1_slotOut_self (κ := κ) P t v₀ E₀ᴴ
  have hR := phiY_mul_RsEnv (k := k) (κ := κ) P π hlam (s := s) (t := t) v₀
  have hP : phiY P t v₀ * PstEnv P k κ s t =
      (tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).bellAt (Ireg s) .out) * phiY P t v₀ := by
    have hbell : phiY P t v₀ * (refEnvRegs P.L k κ).bellAt (Ireg s) (Oreg t) =
        (refEnvYRegs P k κ).bellAt (Ireg s) .out * phiY P t v₀ := by
      rw [bellAt_eq_sum_single (refEnvRegs P.L k κ) (Ireg_ne_Oreg s t),
        bellAt_eq_sum_single (refEnvYRegs P k κ) (by intro h; cases h),
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine congrArg ((2 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Matrix.mul_assoc, phiY_mul_op1_ne P t v₀ (by intro h; cases h) (Ireg_ne_Oreg s t),
        Matrix.mul_assoc, phiY_mul_op1_slotOut_self P t v₀, ← Matrix.mul_assoc]
    have hcPT : Commute (tagPProjRefEnvY P k κ t)
        ((refEnvYRegs P k κ).bellAt (Ireg s) .out) :=
      commute_bellAt_of_commute_op1 (refEnvYRegs P k κ)
        ((refEnvYTagProjData P k κ).tagP_commute_op1 t) (by intro h; cases h)
    calc (phiY (k := k) (κ := κ) P t v₀) * (tagCProjEnv P k κ s * tagPProjEnv P k κ t *
            (refEnvRegs P.L k κ).bellAt (Ireg s) (Oreg t))
        = (tagCProjRefEnvY P k κ s * tagPProjRefEnvY P k κ t *
            (refEnvYRegs P k κ).bellAt (Ireg s) .out) * phiY (k := k) (κ := κ) P t v₀ := by
          rw [← Matrix.mul_assoc (phiY (k := k) (κ := κ) P t v₀),
            ← Matrix.mul_assoc (phiY (k := k) (κ := κ) P t v₀),
            phiY_mul_tagCProjEnv,
            Matrix.mul_assoc (tagCProjRefEnvY P k κ s) (phiY (k := k) (κ := κ) P t v₀),
            phiY_mul_tagPProjEnv,
            ← Matrix.mul_assoc (tagCProjRefEnvY P k κ s),
            Matrix.mul_assoc _ (phiY (k := k) (κ := κ) P t v₀), hbell]
          simp only [Matrix.mul_assoc]
      _ = (tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).bellAt (Ireg s) .out) *
            (tagPProjRefEnvY P k κ t * phiY (k := k) (κ := κ) P t v₀) := by
          rw [Matrix.mul_assoc (tagCProjRefEnvY P k κ s), hcPT.eq]
          simp only [Matrix.mul_assoc]
      _ = (tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).bellAt (Ireg s) .out) *
            phiY (k := k) (κ := κ) P t v₀ := by
          rw [tagPProjRefEnvY_mul_phiY P t v₀]
  change phiY P t v₀ * (((refEnvRegs P.L k κ).op1 (Oreg t) E₀)ᴴ * RsEnv P k κ π lam s *
      PstEnv P k κ s t * RsEnv P k κ π lam s * (refEnvRegs P.L k κ).op1 (Oreg t) E₀) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEh,
    Matrix.mul_assoc _ (phiY P t v₀), hR,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hP,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hR,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀), hE]
  simp only [Matrix.mul_assoc]

private theorem phiY_mul_avOut_EstEnv (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s t : Fin P.L) (v₀ : TC.Dat k) :
    phiY P t v₀ * (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t) =
      (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) * phiY P t v₀ := by
  rw [(refEnvRegs P.L k κ).avAt_apply, (refEnvYRegs P k κ).avAt_apply,
    refEnvYRegs_op1_out_one P (k := k) (κ := κ),
    sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hQ : phiY P t v₀ * (1 - (refEnvRegs P.L k κ).op1 (Oreg t) 1) =
      (0 : Matrix (RefEnvYCfg P k κ) (LC.Ref k × LowEnv P k κ) ℂ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, phiY_mul_op1_slotOut_self (κ := κ),
      refEnvYRegs_op1_out_one P (k := k) (κ := κ),
      Matrix.one_mul, sub_self]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg ((2 ^ k : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun v _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, phiY_mul_op1_slotOut_self (κ := κ),
    Matrix.mul_assoc _ (phiY P t v₀), phiY_mul_EstEnv (k := k) (κ := κ) P π hlam E₀ s t v₀,
    ← Matrix.mul_assoc _ _ (phiY P t v₀), Matrix.mul_assoc _ (phiY P t v₀),
    phiY_mul_op1_slotOut_self (κ := κ)]
  simp only [Matrix.mul_assoc]

private theorem MY_commute_op1_slotOut (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {t : Fin P.L} {S : Finset (Fin P.L)}
    (hS : S ⊆ (slotSet P (!π)).filter (· < t)) (A : CMatrix (TC.Dat k)) :
    Commute (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S)
      ((refEnvYRegs P k κ).op1 (Oreg t) A) := by
  have hcB : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).op1 (Oreg t) A) := by
    rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
    show ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg ((1 : CMatrix (TC.Dat k)) ⊗ₖ ·)
      (weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
        (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg t).symm
        (fun j _ => (Ireg_ne_Oreg j t).symm) (Ireg_ne_Oreg t t).symm A).eq
  have hcL : Commute (LHAux P k κ π lam E₀ H S) ((refEnvYRegs P k κ).op1 (Oreg t) A) :=
    Commute.sum_left _ _ _ fun s hs =>
      ((refEnvYRegs P k κ).op1_commute
        (fun h => (Finset.mem_filter.mp (hS hs)).2.ne (Oreg_injective h)) _ A).mul_left
        (WsAux_commute_op1_slotOut P π lam E₀ s t A)
  exact hcB.mul_left hcL

private theorem MY_entry_change_slotOut (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {t : Fin P.L}
    {S : Finset (Fin P.L)} (hS : S ⊆ (slotSet P (!π)).filter (· < t))
    (y₁ y₂ : TC.Dat k) (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ)
    (j₁ j₂ v w v₀ : TC.Dat k)
    (he₁ : e₁ t = some (slotLab P t (.tagP j₁ v)))
    (he₂ : e₂ t = some (slotLab P t (.tagP j₂ w))) :
    (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S)
        (y₁, r₁, e₁) (y₂, r₂, e₂) =
      if v = w then
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S)
          (y₁, r₁, Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀))))
          (y₂, r₂, Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀))))
      else 0 := by
  set M := ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S
  have hlink_tagP : ∀ (a b : TC.Dat k) (y y' : TC.Dat k) (r r' : LC.Ref k)
      (e e' : LowEnv P k κ) (j u : TC.Dat k),
      e t = some (slotLab P t (.tagP j u)) →
      (refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single a b 1) (y, r, e) (y', r', e') =
        if y = y' ∧ r = r' ∧ u = a ∧ e' = Function.update e t (some (slotLab P t (.tagP j b)))
        then 1 else 0 := by
    intro a b y y' r r' e e' j u he
    rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
      TC.Regs.refEnv_op1_slotOut]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply,
      TC.Lens.link, TC.slotOutLens, TC.Lens.pi, he]
    have hg' : ∀ (j' u' : TC.Dat k),
        (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get
          (slotLab P t (.tagP j' u')) = some u' := fun j' u' => by
      cases hp : P.pattern t <;> simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    have hs : ∀ b', (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
        (slotLab P t (.tagP j u)) b' = slotLab P t (.tagP j b') := fun b' => by
      cases hp : P.pattern t <;> simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    have hgo : ∀ (j' u' : TC.Dat k),
        (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get
          (some (slotLab P t (.tagP j' u'))) = some u' := fun j' u' => by
      simp [TC.Lens.option, hg']
    have hso : ∀ b',
        (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set
          (some (slotLab P t (.tagP j u))) b' = some (slotLab P t (.tagP j b')) := fun b' => by
      simp [TC.Lens.option, hs]
    rw [hgo j u]
    cases hget' : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e' t) with
    | none =>
      simp only [Option.elim_none, mul_zero]
      symm; rw [if_neg]; rintro ⟨_, _, _, heq⟩
      have : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get (e' t) = some b := by
        rw [heq, Function.update_self, hgo j b]
      rw [hget'] at this; cases this
    | some u' =>
      simp only [Option.elim_some, hso u']
      by_cases hu' : Function.update e t (some (slotLab P t (.tagP j u'))) = e'
      · rw [if_pos hu', Option.elim_some]
        by_cases hy : y = y'
        · subst hy
          by_cases hr : r = r'
          · subst hr
            by_cases hua : u = a
            · subst hua
              by_cases hub : u' = b
              · subst hub; simp [Matrix.single_apply, hu'.symm]
              · simp only [Matrix.single_apply, true_and, if_neg (Ne.symm hub), if_true, if_false,
                  mul_zero, one_mul]
                symm; rw [if_neg]; intro heq
                have h1 := congrFun (heq.symm.trans hu'.symm) t
                simp only [Function.update_self, Option.some.injEq] at h1
                exact hub (LC.Lab1.tagP.inj (slotLab_injective P t h1)).2.symm
            · simp [hua, Matrix.single_apply, Ne.symm hua]
          · simp [hr]
        · simp [hy]
      · rw [if_neg hu', Option.elim_none, mul_zero, mul_zero]
        rw [if_neg]; rintro ⟨_, _, _, heq⟩
        apply hu'
        have h1 := congrFun heq t; rw [Function.update_self] at h1
        rw [h1, hgo j b, Option.some.injEq] at hget'
        subst hget'; exact heq.symm
  have hmul_left_single : ∀ (a b : TC.Dat k) (e : LowEnv P k κ) (j u : TC.Dat k) (q₂ : RefEnvYCfg P k κ),
      e t = some (slotLab P t (.tagP j u)) →
      ((refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single a b 1) * M) (y₁, r₁, e) q₂ =
        if u = a then M (y₁, r₁, Function.update e t (some (slotLab P t (.tagP j b)))) q₂ else 0 := by
    intro a b e j u q₂ he
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hua : u = a
    · rw [if_pos hua, Finset.sum_eq_single y₁]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single (Function.update e t (some (slotLab P t (.tagP j b))))]
          · rw [hlink_tagP a b y₁ y₁ r₁ r₁ e _ j u he, if_pos ⟨rfl, rfl, hua, rfl⟩, one_mul]
          · intro e' _ hne; rw [hlink_tagP a b y₁ y₁ r₁ r₁ e e' j u he, if_neg (by simp [hne]), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by
            rw [hlink_tagP a b y₁ y₁ r₁ r' e e' j u he, if_neg (by simp [Ne.symm hne]), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y' _ hne
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
          rw [hlink_tagP a b y₁ y' r₁ r' e e' j u he, if_neg (by simp [Ne.symm hne]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hua]
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
        rw [hlink_tagP a b y₁ y' r₁ r' e e' j u he, if_neg (by simp [hua]), zero_mul]
  have hmul_right_single : ∀ (a b : TC.Dat k) (q₁ : RefEnvYCfg P k κ) (e : LowEnv P k κ) (j u : TC.Dat k),
      e t = some (slotLab P t (.tagP j u)) →
      (M * (refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single a b 1)) q₁ (y₂, r₂, e) =
        if u = b then M q₁ (y₂, r₂, Function.update e t (some (slotLab P t (.tagP j a)))) else 0 := by
    intro a b q₁ e j u he
    have hE_eq : ∀ (y' : TC.Dat k) (r' : LC.Ref k) (e' : LowEnv P k κ),
        (refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single a b 1) (y', r', e') (y₂, r₂, e) =
          if y' = y₂ ∧ r' = r₂ ∧ u = b ∧ e' = Function.update e t (some (slotLab P t (.tagP j a)))
          then 1 else 0 := by
      intro y' r' e'
      have hH := (refEnvYRegs P k κ).op1_conjTranspose (Oreg t) (Matrix.single a b (1 : ℂ))
      have h1 := congrFun (congrFun hH (y₂, r₂, e)) (y', r', e')
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_single, star_one] at h1
      have h2 := hlink_tagP b a y₂ y' r₂ r' e e' j u he
      rw [h2] at h1
      have h3 := congrArg star h1
      rw [star_star] at h3
      rw [h3]
      by_cases hy : y' = y₂ <;> by_cases hr : r' = r₂ <;> by_cases hu : u = b <;>
        by_cases he' : e' = Function.update e t (some (slotLab P t (.tagP j a))) <;>
        simp [hy, hr, hu, he', eq_comm, Ne.symm]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hub : u = b
    · rw [if_pos hub, Finset.sum_eq_single y₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single (Function.update e t (some (slotLab P t (.tagP j a))))]
          · rw [hE_eq, if_pos ⟨rfl, rfl, hub, rfl⟩, mul_one]
          · intro e' _ hne; rw [hE_eq, if_neg (by simp [hne]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hne; exact Finset.sum_eq_zero fun e' _ => by
            rw [hE_eq, if_neg (by simp [hne]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y' _ hne
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
          rw [hE_eq, if_neg (by simp [hne]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hub]
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => by
        rw [hE_eq, if_neg (by simp [hub]), mul_zero]
  by_cases hvw : v = w
  · subst hvw; rw [if_pos rfl]
    have hc := congrFun (congrFun (MY_commute_op1_slotOut P π θ lam D₀ E₀ H hS
      (Matrix.single v v₀ 1)).eq (y₁, r₁, e₁))
      (y₂, r₂, Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀))))
    have hL := hmul_right_single v v₀ (y₁, r₁, e₁)
      (Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀)))) j₂ v₀ (Function.update_self ..)
    have hR := hmul_left_single v v₀ e₁ j₁ v
      (y₂, r₂, Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀)))) he₁
    rw [hL, hR, if_pos rfl, if_pos rfl, Function.update_idem,
      show Function.update e₂ t (some (slotLab P t (.tagP j₂ v))) = e₂ by
        rw [← he₂, Function.update_eq_self]] at hc
    exact hc
  · rw [if_neg hvw]
    have hc := congrFun (congrFun (MY_commute_op1_slotOut P π θ lam D₀ E₀ H hS
      (Matrix.single v v 1)).eq (y₁, r₁, e₁)) (y₂, r₂, e₂)
    have hL := hmul_right_single v v (y₁, r₁, e₁) e₂ j₂ w he₂
    have hR := hmul_left_single v v e₁ j₁ v (y₂, r₂, e₂) he₁
    rw [hL, hR, if_neg (Ne.symm hvw), if_pos rfl,
      show Function.update e₁ t (some (slotLab P t (.tagP j₁ v))) = e₁ by
        rw [← he₁, Function.update_eq_self]] at hc
    exact hc.symm

end LAppNormLowAux

/-- Entrywise `O_t → Y` replacement: on `P`-tagged configurations at `t ∈ slotSet P π`,
`N · B_{Ht}(S)` agrees with `(1_Y ⊗ B_t) L_H(S)` with `O_t` moved to `Y` (and a dummy `v₀` left
in `O_t`). -/
theorem BHtSet_apply_eq_auxY (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {t : Fin P.L} (ht : t ∈ slotSet P π)
    {S : Finset (Fin P.L)} (hS : S ⊆ (slotSet P (!π)).filter (· < t))
    (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) (j₁ j₂ y₁ y₂ v₀ : TC.Dat k)
    (he₁ : e₁ t = some (slotLab P t (.tagP j₁ y₁)))
    (he₂ : e₂ t = some (slotLab P t (.tagP j₂ y₂))) :
    (4 ^ k : ℂ) * BHtSet P k κ π θ lam D₀ E₀ H S t (r₁, e₁) (r₂, e₂) =
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
        LHAux P k κ π lam E₀ H S)
        (y₁, r₁, Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀))))
        (y₂, r₂, Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀)))) := by
  have hfilt : S.filter (· < t) = S := Finset.filter_true_of_mem fun s hs => (Finset.mem_filter.mp (hS hs)).2
  have hBH : (4 ^ k : ℂ) • BHtSet P k κ π θ lam D₀ E₀ H S t =
      BtEnv P k κ π θ D₀ t * ∑ s ∈ S,
        (refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
          (EstEnv P k κ π lam E₀ s t -
            (refEnvRegs P.L k κ).avAt (Oreg t) (EstEnv P k κ π lam E₀ s t)) := by
    rw [BHtSet_eq_BtEnv_mul P π θ lam D₀ E₀ H S ht, hfilt, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)), one_smul]
  have hinter : LAppNormLowAux.phiY P t v₀ * ((4 ^ k : ℂ) • BHtSet P k κ π θ lam D₀ E₀ H S t) =
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S) *
        LAppNormLowAux.phiY P t v₀ := by
    rw [hBH, LHAux, ← Matrix.mul_assoc, LAppNormLowAux.phiY_mul_BtEnv P π hθ D₀ t v₀,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s ≠ t := (Finset.mem_filter.mp (hS hs)).2.ne
    rw [← Matrix.mul_assoc,
      LAppNormLowAux.phiY_mul_op1_ne P t v₀ (by intro h; cases h) (fun h => hst (Oreg_injective h)),
      Matrix.mul_assoc, Matrix.mul_sub,
      LAppNormLowAux.phiY_mul_EstEnv P π hlam E₀ s t v₀,
      LAppNormLowAux.phiY_mul_avOut_EstEnv P π hlam E₀ s t v₀,
      ← Matrix.sub_mul, ← WsAux, ← Matrix.mul_assoc]
  have h := congrFun (congrFun hinter
    (y₁, r₁, Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀))))) (r₂, e₂)
  rw [LAppNormLowAux.phiY_mul_apply P t v₀ _ y₁ r₁ e₁ j₁ he₁,
    LAppNormLowAux.mul_phiY_apply P t v₀ _ _ y₂ r₂ e₂ j₂ he₂] at h
  simpa only [Matrix.smul_apply, smul_eq_mul] using h

/-- **Replacing `O_t` by auxiliary `Y` in each square** (`weights.tex` lines 248–255, `[L23]`(1)):
for any vector `x` blank at `t` and any outward slot `t ∈ slotSet P π`, applying `slotOp t` makes
`O_t` maximally mixed independently of earlier registers and `I_t`, so
`N² ‖B_{Ht}(S) (slotOp t x)‖₂² = n⁻¹ ∑_y ‖(1_Y ⊗ B_t) L_H(S) (|y⟩_Y ⊗ slotOp t x)‖₂²`. -/
theorem normSq_liftRun_BHtSet_eq_auxY (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (ϕ : LC.Theta1 k κ) (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {t : Fin P.L} (ht : t ∈ slotSet P π)
    {S : Finset (Fin P.L)} (hS : S ⊆ (slotSet P (!π)).filter (· < t))
    {x : LowOmega P k κ → ℂ} (hx : LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ x = x) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    (4 ^ k : ℝ) ^ 2 *
      ∑ ω, ‖(LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ H S t) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x)) ω‖ ^ 2 =
    (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
      ∑ ω, ‖(LC.liftRun P (toRefY P k κ
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
          LHAux P k κ π lam E₀ H S)) *ᵥ
        embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x)) ω‖ ^ 2 := by
  intro VA VB
  let u := LC.slotOp P (LC.Ref k) VA VB t *ᵥ x
  let B := BHtSet P k κ π θ lam D₀ E₀ H S t
  let MY := ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S
  let v₀ : TC.Dat k := fun _ => 0
  have hS_sub : S ⊆ slotSet P (!π) := hS.trans (Finset.filter_subset _ _)
  -- Amplitude of `slotKraus t (slotLab t (.tagP j v))` independent of `j, v`.
  let α : ℂ := (if P.pattern t then (Real.sqrt (1 - ηB) : ℂ) * (Real.sqrt r : ℂ)
    else (Real.sqrt (1 - ηA) : ℂ) * (Real.sqrt 1 : ℂ)) * (Real.sqrt (2 ^ k) : ℂ)⁻¹
  have hkraus : ∀ (j v : TC.Dat k) (x_out x_in : Fin D),
      P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t (slotLab P t (.tagP j v)) x_out x_in =
        α * S_sec.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) x_out x_in := by
    intro j v x_out x_in
    cases hp : P.pattern t
    · rw [slotLab_of_false P hp, TC.Protocol.slotKraus, hp, TC.Protocol.boxKraus_false_inl,
        TC.EnvBox.krausOf_iso, LC.boxA1, LC.kraus_box1_tagP]
      simp [α, hp, LC.box1, mul_assoc]
    · rw [slotLab_of_true P hp, TC.Protocol.slotKraus, hp, TC.Protocol.boxKraus_true_inr,
        TC.EnvBox.krausOf_iso, LC.boxB1, LC.kraus_box1_tagP]
      simp [α, hp, LC.box1, mul_assoc]
  let f : P.Mem × LC.Ref k × LowEnv P k κ × Fin 2 × TC.Dat k → ℂ := fun ⟨m, r', e', h, j⟩ =>
    α * x ((S_sec.lvl .zero h j, m), r', e')
  have hu_tagP : ∀ (x_out : Fin D) (m : P.Mem) (r' : LC.Ref k) (e : LowEnv P k κ) (j v : TC.Dat k),
      e t = some (slotLab P t (.tagP j v)) →
      u ((x_out, m), r', e) = match S_sec.e x_out with
        | Sum.inl (.one, h, v') => if v' = v then f (m, r', Function.update e t none, h, j) else 0
        | _ => 0 := by
    intro x_out m r' e j v he
    simp only [u, Matrix.mulVec, dotProduct, LC.slotOp_apply]
    rw [Fintype.sum_prod_type]
    have hsum : ∑ p : Fin D × P.Mem, ∑ q : LC.Ref k × LowEnv P k κ,
        (if m = p.2 ∧ r' = q.1 ∧ Function.update e t none = q.2 then
          (e t).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t l x_out p.1
         else 0) * x (p, q) =
        ∑ x_in : Fin D, α * S_sec.coreOp (Matrix.single .one .zero 1) 1
          (Matrix.single v j 1) x_out x_in * x ((x_in, m), r', Function.update e t none) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x_in _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single (Function.update e t none)]
          · simp [he, hkraus]
          · intro e' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r'' _ hne; exact Finset.sum_eq_zero fun e' _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro m' _ hne
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun e' _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    cases hxout : S_sec.e x_out with
    | inr z =>
      refine Finset.sum_eq_zero fun x_in _ => ?_
      have h0 : S_sec.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) x_out x_in = 0 := by
        rw [TC.Sectors.coreOp, TC.Sectors.blockOp, Matrix.submatrix_apply, hxout]
        cases S_sec.e x_in <;> rfl
      simp [h0]
    | inl p =>
      rcases p with ⟨pa, h, v'⟩
      have hxout_eq : x_out = S_sec.lvl pa h v' := by
        apply S_sec.e.injective; simp [hxout, TC.Sectors.lvl]
      rw [hxout_eq]
      cases pa with
      | zero =>
        refine Finset.sum_eq_zero fun x_in _ => ?_
        cases hxin : S_sec.e x_in with
        | inr z => simp [TC.Sectors.coreOp, TC.Sectors.blockOp, hxout_eq, hxin]
        | inl p' =>
          rcases p' with ⟨pa', h', j'⟩
          have hxin_eq : x_in = S_sec.lvl pa' h' j' := by apply S_sec.e.injective; simp [hxin, TC.Sectors.lvl]
          rw [hxin_eq]; simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
      | bot =>
        refine Finset.sum_eq_zero fun x_in _ => ?_
        cases hxin : S_sec.e x_in with
        | inr z => simp [TC.Sectors.coreOp, TC.Sectors.blockOp, hxout_eq, hxin]
        | inl p' =>
          rcases p' with ⟨pa', h', j'⟩
          have hxin_eq : x_in = S_sec.lvl pa' h' j' := by apply S_sec.e.injective; simp [hxin, TC.Sectors.lvl]
          rw [hxin_eq]; simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
      | one =>
        rw [Finset.sum_eq_single (S_sec.lvl .zero h j)]
        · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.kroneckerMap_apply,
            Matrix.single_apply, Matrix.one_apply, true_and, and_true, if_true, mul_one, one_mul,
            f]
          by_cases hv : v' = v
          · rw [if_pos hv, if_pos hv.symm, mul_one]
          · rw [if_neg hv, if_neg (fun h' => hv h'.symm), mul_zero, zero_mul]
        · intro x_in _ hne
          cases hxin : S_sec.e x_in with
          | inr z => simp [TC.Sectors.coreOp, TC.Sectors.blockOp, hxin]
          | inl p' =>
            rcases p' with ⟨pa', h', j'⟩
            have hxin_eq : x_in = S_sec.lvl pa' h' j' := by apply S_sec.e.injective; simp [hxin, TC.Sectors.lvl]
            rw [hxin_eq] at hne ⊢
            simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.kroneckerMap_apply,
              Matrix.single_apply, Matrix.one_apply, true_and]
            have : ¬ (pa' = .zero ∧ h' = h ∧ j' = j) := fun ⟨a, b, c⟩ => hne (by subst a; subst b; subst c; rfl)
            by_cases h1 : pa' = .zero
            · by_cases h2 : h' = h
              · by_cases h3 : j' = j
                · exact absurd ⟨h1, h2, h3⟩ this
                · simp [h1, h2, h3, Ne.symm h3]
              · simp [h1, h2, Ne.symm h2]
            · simp [h1, Ne.symm h1]
        · intro h; exact absurd (Finset.mem_univ _) h
  -- Both `B` and `MY` absorb `tagPProjEnv t` / `tagPProjRefEnvY t` on both sides.
  have hB_l : tagPProjEnv P k κ t * B = B := tagPProjEnv_mul_BHtSet P π θ lam D₀ E₀ H S t
  have hB_r : B * tagPProjEnv P k κ t = B := BHtSet_mul_tagPProjEnv P π hθ hlam D₀ E₀ H hS_sub t
  have hMY_l : tagPProjRefEnvY P k κ t * MY = MY := by
    change tagPProjRefEnvY P k κ t * (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * _) = _
    rw [← Matrix.mul_assoc, tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      tagPProjEnv_mul_BtEnv]
  have hMY_r : MY * tagPProjRefEnvY P k κ t = MY := by
    have hc : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
        (LHAux P k κ π lam E₀ H S) := one_kron_BtEnv_commute_LHAux P π θ lam D₀ E₀ H hS_sub t
    have hBtP : BtEnv P k κ π θ D₀ t * tagPProjEnv P k κ t = BtEnv P k κ π θ D₀ t := by
      have h := congrArg (Matrix.conjTranspose : CMatrix (LC.Ref k × LowEnv P k κ) → _)
        (tagPProjEnv_mul_BtEnv (k := k) (κ := κ) P π θ D₀ t)
      rwa [Matrix.conjTranspose_mul, (BtEnv_posSemidef P π hθ D₀ t).isHermitian.eq,
        (tagPProjEnv_isHermitian P t).eq] at h
    calc MY * tagPProjRefEnvY P k κ t
        = LHAux P k κ π lam E₀ H S * (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
            tagPProjRefEnvY P k κ t) := by dsimp only [MY]; rw [hc.eq, Matrix.mul_assoc]
      _ = LHAux P k κ π lam E₀ H S * ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) := by
          rw [tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hBtP]
      _ = MY := hc.symm.eq
  -- Common core expression indexed by `(m, h, y₁, y₂, r₁, e₁₀)` where `e₁₀ t = none`.
  let G : P.Mem → Fin 2 → TC.Dat k → TC.Dat k → LC.Ref k → LowEnv P k κ → ℂ :=
    fun m h y₁ y₂ r₁ e₁₀ =>
      ∑ j₁ : TC.Dat k, ∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, ∑ j₂ : TC.Dat k,
        if e₁₀ t = none ∧ e₂₀ t = none then
          MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
            (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
          f (m, r₂, e₂₀, h, j₂)
        else 0
  -- Helper: split `e : LowEnv` with `isSlotTagP t (e t)` into `(e₀, j, v)` with `e₀ t = none`.
  let splitTag : LowEnv P k κ → Option (LowEnv P k κ × TC.Dat k × TC.Dat k) := fun e =>
    match e t with
    | some l =>
      if P.pattern t then
        match l with | Sum.inr (.tagP j v) => some (Function.update e t none, j, v) | _ => none
      else
        match l with | Sum.inl (.tagP j v) => some (Function.update e t none, j, v) | _ => none
    | none => none
  have hsplit_eq : ∀ (e : LowEnv P k κ) (e₀ : LowEnv P k κ) (j v : TC.Dat k),
      splitTag e = some (e₀, j, v) ↔ e₀ t = none ∧ e = Function.update e₀ t (some (slotLab P t (.tagP j v))) := by
    intro e e₀ j v
    constructor
    · intro h
      simp only [splitTag] at h
      cases het : e t with
      | none => simp [het] at h
      | some l =>
        rw [het] at h
        cases hp : P.pattern t <;> simp only [hp, if_true, if_false] at h
        · cases l with
          | inl l' =>
            cases l' with
            | tagP j' v' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨Function.update_self .., funext fun i => ?_⟩
              by_cases hi : i = t
              · subst hi; simp [het, slotLab_of_false P hp]
              · simp [Function.update_of_ne hi]
            | _ => simp at h
          | inr l' => simp at h
        · cases l with
          | inl l' => simp at h
          | inr l' =>
            cases l' with
            | tagP j' v' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨Function.update_self .., funext fun i => ?_⟩
              by_cases hi : i = t
              · subst hi; simp [het, slotLab_of_true P hp]
              · simp [Function.update_of_ne hi]
            | _ => simp at h
    · rintro ⟨he0, rfl⟩
      have hup : Function.update e₀ t none = e₀ := Function.update_eq_self_iff.mpr he0.symm
      simp only [splitTag, Function.update_self]
      cases hp : P.pattern t
      · simp [slotLab_of_false P hp, hp, Function.update_idem, hup]
      · simp [slotLab_of_true P hp, hp, Function.update_idem, hup]
  have htag_iff : ∀ (e : LowEnv P k κ),
      isSlotTagP P t (e t) = true ↔ ∃ j v : TC.Dat k, e t = some (slotLab P t (.tagP j v)) :=
    fun e => isSlotTagP_eq_true_iff P t (e t)
  have hsum_tagP_env : ∀ (g : LowEnv P k κ → ℝ),
      (∀ e, isSlotTagP P t (e t) = false → g e = 0) →
      ∑ e : LowEnv P k κ, g e =
        ∑ e₀ : LowEnv P k κ, if e₀ t = none then
          ∑ j : TC.Dat k, ∑ v : TC.Dat k, g (Function.update e₀ t (some (slotLab P t (.tagP j v))))
        else 0 := by
    intro g hg
    have hL : ∑ e : LowEnv P k κ, g e =
        ∑ e ∈ Finset.univ.filter (fun e : LowEnv P k κ => isSlotTagP P t (e t) = true), g e := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hne => hg e ?_
      cases h : isSlotTagP P t (e t)
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩) hne
    rw [hL]
    symm
    have hR : ∑ e₀ : LowEnv P k κ, (if e₀ t = none then
          ∑ j : TC.Dat k, ∑ v : TC.Dat k, g (Function.update e₀ t (some (slotLab P t (.tagP j v)))) else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : LowEnv P k κ × TC.Dat k × TC.Dat k => p.1 t = none),
          g (Function.update p.1 t (some (slotLab P t (.tagP p.2.1 p.2.2)))) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e₀ _ => ?_
      rw [Fintype.sum_prod_type]
      split_ifs <;> simp
    rw [hR]
    refine Finset.sum_bij (fun p _ => Function.update p.1 t (some (slotLab P t (.tagP p.2.1 p.2.2))))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htag_iff _).mpr ⟨p.2.1, p.2.2, Function.update_self ..⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 t = none := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 t = none := (Finset.mem_filter.mp hp₂).2
      have ht_eq := congrFun heq t
      simp only [Function.update_self, Option.some.injEq] at ht_eq
      have hjv := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
      have he0 : p₁.1 = p₂.1 := funext fun i => by
        by_cases hi : i = t
        · subst hi; rw [h1, h2]
        · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
      exact Prod.ext he0 (Prod.ext hjv.1 hjv.2)
    · intro e he
      obtain ⟨j, v, het⟩ := (htag_iff e).mp (Finset.mem_filter.mp he).2
      refine ⟨(Function.update e t none, j, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self ..⟩, ?_⟩
      funext i
      by_cases hi : i = t
      · subst hi; simp [het]
      · simp [Function.update_of_ne hi]
  have hsum_tagP_env_c : ∀ (g : LowEnv P k κ → ℂ),
      (∀ e, isSlotTagP P t (e t) = false → g e = 0) →
      ∑ e : LowEnv P k κ, g e =
        ∑ e₀ : LowEnv P k κ, if e₀ t = none then
          ∑ j : TC.Dat k, ∑ v : TC.Dat k, g (Function.update e₀ t (some (slotLab P t (.tagP j v))))
        else 0 := by
    intro g hg
    have hL : ∑ e : LowEnv P k κ, g e =
        ∑ e ∈ Finset.univ.filter (fun e : LowEnv P k κ => isSlotTagP P t (e t) = true), g e := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hne => hg e ?_
      cases h : isSlotTagP P t (e t)
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩) hne
    rw [hL]
    symm
    have hR : ∑ e₀ : LowEnv P k κ, (if e₀ t = none then
          ∑ j : TC.Dat k, ∑ v : TC.Dat k, g (Function.update e₀ t (some (slotLab P t (.tagP j v)))) else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : LowEnv P k κ × TC.Dat k × TC.Dat k => p.1 t = none),
          g (Function.update p.1 t (some (slotLab P t (.tagP p.2.1 p.2.2)))) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e₀ _ => ?_
      rw [Fintype.sum_prod_type]
      split_ifs <;> simp
    rw [hR]
    refine Finset.sum_bij (fun p _ => Function.update p.1 t (some (slotLab P t (.tagP p.2.1 p.2.2))))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htag_iff _).mpr ⟨p.2.1, p.2.2, Function.update_self ..⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 t = none := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 t = none := (Finset.mem_filter.mp hp₂).2
      have ht_eq := congrFun heq t
      simp only [Function.update_self, Option.some.injEq] at ht_eq
      have hjv := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
      have he0 : p₁.1 = p₂.1 := funext fun i => by
        by_cases hi : i = t
        · subst hi; rw [h1, h2]
        · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
      exact Prod.ext he0 (Prod.ext hjv.1 hjv.2)
    · intro e he
      obtain ⟨j, v, het⟩ := (htag_iff e).mp (Finset.mem_filter.mp he).2
      refine ⟨(Function.update e t none, j, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self ..⟩, ?_⟩
      funext i
      by_cases hi : i = t
      · subst hi; simp [het]
      · simp [Function.update_of_ne hi]
  -- Entrywise vanishing off `tagP` at `t` for `B` and `MY`.
  have hB_l_zero : ∀ q₁ q₂, isSlotTagP P t (q₁.2 t) = false → B q₁ q₂ = 0 := by
    intro q₁ q₂ h; rw [← hB_l, tagPProjEnv, Matrix.diagonal_mul, if_neg (by simp [h]), zero_mul]
  have hB_r_zero : ∀ q₁ q₂, isSlotTagP P t (q₂.2 t) = false → B q₁ q₂ = 0 := by
    intro q₁ q₂ h; rw [← hB_r, tagPProjEnv, Matrix.mul_diagonal, if_neg (by simp [h]), mul_zero]
  have hMY_l_zero : ∀ q₁ q₂, isSlotTagP P t (q₁.2.2 t) = false → MY q₁ q₂ = 0 := by
    intro q₁ q₂ h
    have hdiag : tagPProjRefEnvY P k κ t =
        Matrix.diagonal (fun q : RefEnvYCfg P k κ => if isSlotTagP P t (q.2.2 t) then (1 : ℂ) else 0) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [tagPProjRefEnvY, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Prod.ext_iff]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [← hMY_l, hdiag, Matrix.diagonal_mul, if_neg (by simp [h]), zero_mul]
  have hMY_r_zero : ∀ q₁ q₂, isSlotTagP P t (q₂.2.2 t) = false → MY q₁ q₂ = 0 := by
    intro q₁ q₂ h
    have hdiag : tagPProjRefEnvY P k κ t =
        Matrix.diagonal (fun q : RefEnvYCfg P k κ => if isSlotTagP P t (q.2.2 t) then (1 : ℂ) else 0) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [tagPProjRefEnvY, tagPProjEnv, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Prod.ext_iff]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [← hMY_r, hdiag, Matrix.mul_diagonal, if_neg (by simp [h]), mul_zero]
  -- Non-recursive product-sum unpackers (avoiding expanding `LC.Ref k`).
  have hsum_low : ∀ (g : LowOmega P k κ → ℂ),
      ∑ ω : LowOmega P k κ, g ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ, g ((x, m), r', e') :=
    fun g => by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hsum_low_r : ∀ (g : LowOmega P k κ → ℝ),
      ∑ ω : LowOmega P k κ, g ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ, g ((x, m), r', e') :=
    fun g => by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hsum_refY : ∀ (g : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ),
      ∑ ω, g ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ y' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
          g ((x, m), (y', r'), e') := fun g => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_prod_type _
  have hsum_refY_r : ∀ (g : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℝ),
      ∑ ω, g ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ y' : TC.Dat k, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
          g ((x, m), (y', r'), e') := fun g => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_prod_type _
  -- Evaluate LHS and match RHS.
  have hLHS : (4 ^ k : ℝ) ^ 2 * ∑ ω, ‖(LC.liftRun P B *ᵥ u) ω‖ ^ 2 =
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y u) ω‖ ^ 2 := by
    have hmul_norm : ∀ ω, (4 ^ k : ℝ) ^ 2 * ‖(LC.liftRun P B *ᵥ u) ω‖ ^ 2 =
        ‖(4 ^ k : ℂ) * (LC.liftRun P B *ᵥ u) ω‖ ^ 2 := fun ω => by
      rw [norm_mul, mul_pow]; congr 1; norm_cast
    simp_rw [Finset.mul_sum, hmul_norm]
    rw [hsum_low_r]
    -- Split `x_out` via `S_sec.e`: only `.one, h, y₂` survive.
    have hx_split : ∀ (g : Fin D → ℝ),
        (∀ x_out, (∀ h y₂, x_out ≠ S_sec.lvl .one h y₂) → g x_out = 0) →
        ∑ x_out : Fin D, g x_out = ∑ h : Fin 2, ∑ y₂ : TC.Dat k, g (S_sec.lvl .one h y₂) := by
      intro g hg
      rw [← S_sec.e.symm.sum_comp g, Fintype.sum_sum_type]
      have h2 : ∑ z : Fin (D - 6 * 2 ^ k), g (S_sec.e.symm (Sum.inr z)) = 0 :=
        Finset.sum_eq_zero fun z _ => hg _ fun h y₂ he => by
          have := congrArg S_sec.e he; simp [TC.Sectors.lvl] at this
      rw [h2, add_zero, Fintype.sum_prod_type (f := fun p : TC.Path × (Fin 2 × TC.Dat k) => _)]
      have hsplit2 : ∀ pa : TC.Path,
          ∑ y : Fin 2 × TC.Dat k, g (S_sec.e.symm (Sum.inl (pa, y))) =
            ∑ h : Fin 2, ∑ y₂ : TC.Dat k, g (S_sec.e.symm (Sum.inl (pa, h, y₂))) := fun pa =>
        Fintype.sum_prod_type _
      simp_rw [hsplit2]
      have h0 : ∀ pa : TC.Path, pa ≠ .one → ∑ h : Fin 2, ∑ y₂ : TC.Dat k,
          g (S_sec.e.symm (Sum.inl (pa, h, y₂))) = 0 := fun pa hpa =>
        Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun y₂ _ =>
          hg _ fun h' y₂' he => by
            have := congrArg S_sec.e he; simp [TC.Sectors.lvl] at this; exact hpa this.1
      rw [Finset.sum_eq_single .one]
      · rfl
      · intro pa _ hpa; exact h0 pa hpa
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx_split _ (fun x_out hne => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r₁ _ =>
      Finset.sum_eq_zero fun e₁ _ => by
        have hz : (LC.liftRun P B *ᵥ u) ((x_out, m), r₁, e₁) = 0 := by
          rw [Matrix.mulVec, dotProduct, hsum_low]; simp only [LC.liftRun_apply]
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
            Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun e₂ _ => ?_
          by_cases hxm : (x_out, m) = (x', m')
          · rcases Prod.mk.inj hxm with ⟨rfl, rfl⟩
            rw [if_pos rfl]
            by_cases htag : isSlotTagP P t (e₂ t) = true
            · obtain ⟨j₂, v₂, he₂⟩ := (htag_iff e₂).mp htag
              rw [hu_tagP x_out m r₂ e₂ j₂ v₂ he₂]
              cases hxout : S_sec.e x_out with
              | inr z => simp
              | inl p =>
                rcases p with ⟨pa, h, v'⟩
                cases pa <;> try simp
                exact absurd (by apply S_sec.e.injective; simp [hxout, TC.Sectors.lvl]) (hne h v')
            · have hf : isSlotTagP P t (e₂ t) = false := Bool.eq_false_iff.mpr htag
              rw [hB_r_zero _ _ hf, zero_mul]
          · simp [hxm]
        simp [hz])]
    -- Rewrite each surviving entry `(S_sec.lvl .one h y₂, m, r₁, e₁)` using `BHtSet_apply_eq_auxY`.
    have hval : ∀ (h : Fin 2) (y₂ : TC.Dat k) (m : P.Mem) (r₁ : LC.Ref k) (e₁ : LowEnv P k κ),
        ‖(4 ^ k : ℂ) * (LC.liftRun P B *ᵥ u) ((S_sec.lvl .one h y₂, m), r₁, e₁)‖ ^ 2 =
        if isSlotTagP P t (e₁ t) = true then
          ‖(4 ^ k : ℂ) * (LC.liftRun P B *ᵥ u) ((S_sec.lvl .one h y₂, m), r₁, e₁)‖ ^ 2
        else 0 := fun h y₂ m r₁ e₁ => by
      split_ifs with htag
      · rfl
      · have hf : isSlotTagP P t (e₁ t) = false := Bool.eq_false_iff.mpr htag
        have hz : (LC.liftRun P B *ᵥ u) ((S_sec.lvl .one h y₂, m), r₁, e₁) = 0 := by
          rw [Matrix.mulVec, dotProduct, hsum_low]; simp only [LC.liftRun_apply]
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
            Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun e₂ _ => ?_
          split_ifs
          · rw [hB_l_zero _ _ hf, zero_mul]
          · simp
        simp [hz]
    have hval_tag : ∀ (h : Fin 2) (y₂ : TC.Dat k) (m : P.Mem) (r₁ : LC.Ref k)
        (e₁₀ : LowEnv P k κ) (j₁ y₁ : TC.Dat k), e₁₀ t = none →
        (4 ^ k : ℂ) * (LC.liftRun P B *ᵥ u)
          ((S_sec.lvl .one h y₂, m), r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ y₁)))) =
        ∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, if e₂₀ t = none then
          ∑ j₂ : TC.Dat k,
            MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
              (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
            f (m, r₂, e₂₀, h, j₂)
        else 0 := by
      intro h y₂ m r₁ e₁₀ j₁ y₁ he10
      set e₁ := Function.update e₁₀ t (some (slotLab P t (.tagP j₁ y₁)))
      have he₁ : e₁ t = some (slotLab P t (.tagP j₁ y₁)) := Function.update_self ..
      rw [Matrix.mulVec, dotProduct, hsum_low]; simp only [LC.liftRun_apply]
      rw [Finset.sum_eq_single (S_sec.lvl .one h y₂)]
      · rw [Finset.sum_eq_single m]
        · simp only [if_true]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.mul_sum]
          rw [hsum_tagP_env_c (fun e₂ => (4 ^ k : ℂ) *
            (B (r₁, e₁) (r₂, e₂) * u ((S_sec.lvl .one h y₂, m), r₂, e₂)))
            (fun e₂ hf => by simp [hB_r_zero (r₁, e₁) (r₂, e₂) hf])]
          refine Finset.sum_congr rfl fun e₂₀ _ => ?_
          split_ifs with he20
          · refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.sum_eq_single y₂]
            · set e₂ := Function.update e₂₀ t (some (slotLab P t (.tagP j₂ y₂)))
              have he₂ : e₂ t = some (slotLab P t (.tagP j₂ y₂)) := Function.update_self ..
              rw [← mul_assoc,
                BHtSet_apply_eq_auxY P π hθ hlam D₀ E₀ H ht hS r₁ r₂ e₁ e₂ j₁ j₂ y₁ y₂ v₀ he₁ he₂,
                hu_tagP (S_sec.lvl .one h y₂) m r₂ e₂ j₂ y₂ he₂]
              simp only [TC.Sectors.lvl, Equiv.apply_symm_apply, if_true,
                show Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀))) =
                  Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))) from Function.update_idem ..,
                show Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀))) =
                  Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀))) from Function.update_idem ..,
                show Function.update e₂ t none = e₂₀ by
                  rw [Function.update_idem, Function.update_eq_self_iff.mpr he20.symm]]
              rfl
            · intro v₂ _ hne
              set e₂ := Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₂)))
              have he₂ : e₂ t = some (slotLab P t (.tagP j₂ v₂)) := Function.update_self ..
              rw [hu_tagP (S_sec.lvl .one h y₂) m r₂ e₂ j₂ v₂ he₂]
              simp [TC.Sectors.lvl, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        · intro m' _ hne; exact Finset.sum_eq_zero fun r₂ _ =>
            Finset.sum_eq_zero fun e₂ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun m' _ =>
          Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun e₂ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Assemble LHS by splitting `e₁` and reordering sums.
    have he1_rewrite : ∀ (h : Fin 2) (y₂ : TC.Dat k) (m : P.Mem) (r₁ : LC.Ref k),
        ∑ e₁ : LowEnv P k κ, ‖(4 ^ k : ℂ) * (LC.liftRun P B *ᵥ u) ((S_sec.lvl .one h y₂, m), r₁, e₁)‖ ^ 2 =
        ∑ e₁₀ : LowEnv P k κ, if e₁₀ t = none then ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
          ‖∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, if e₂₀ t = none then ∑ j₂ : TC.Dat k,
            MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
              (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
            f (m, r₂, e₂₀, h, j₂) else 0‖ ^ 2 else 0 := by
      intro h y₂ m r₁
      rw [hsum_tagP_env _ (fun e₁ hf => by rw [hval, if_neg (by simp [hf])])]
      refine Finset.sum_congr rfl fun e₁₀ _ => ?_
      split_ifs with he10
      · exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun y₁ _ => by
          rw [hval_tag h y₂ m r₁ e₁₀ j₁ y₁ he10]
      · rfl
    simp_rw [he1_rewrite]
    -- Reorder LHS sums to match RHS inner core `Q`.
    let Q : P.Mem → Fin 2 → TC.Dat k → TC.Dat k → LC.Ref k → LowEnv P k κ → ℝ :=
      fun m h y₂ y₁ r₁ e₁₀ =>
        if e₁₀ t = none then ∑ j₁ : TC.Dat k,
          ‖∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, if e₂₀ t = none then ∑ j₂ : TC.Dat k,
            MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
              (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
            f (m, r₂, e₂₀, h, j₂) else 0‖ ^ 2
        else 0
    have hLHS_Q : ∑ h : Fin 2, ∑ y₂ : TC.Dat k, ∑ m : P.Mem, ∑ r₁ : LC.Ref k,
        ∑ e₁₀ : LowEnv P k κ,
          (if e₁₀ t = none then ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
            ‖∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, if e₂₀ t = none then ∑ j₂ : TC.Dat k,
              MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
                (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
              f (m, r₂, e₂₀, h, j₂) else 0‖ ^ 2
          else 0) =
        ∑ y₂ : TC.Dat k, ∑ h : Fin 2, ∑ m : P.Mem, ∑ y₁ : TC.Dat k, ∑ r₁ : LC.Ref k,
          ∑ e₁₀ : LowEnv P k κ, Q m h y₂ y₁ r₁ e₁₀ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun m _ => ?_
      have hswap : ∀ r₁ : LC.Ref k,
          ∑ e₁₀ : LowEnv P k κ, (if e₁₀ t = none then ∑ j₁, ∑ y₁,
            ‖∑ r₂, ∑ e₂₀, if e₂₀ t = none then ∑ j₂,
              MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
                (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
              f (m, r₂, e₂₀, h, j₂) else 0‖ ^ 2 else 0) =
          ∑ y₁ : TC.Dat k, ∑ e₁₀ : LowEnv P k κ, Q m h y₂ y₁ r₁ e₁₀ := fun r₁ => by
        calc ∑ e₁₀, (if e₁₀ t = none then ∑ j₁, ∑ y₁, _ else 0)
            = ∑ e₁₀, ∑ y₁, Q m h y₂ y₁ r₁ e₁₀ :=
              Finset.sum_congr rfl fun e₁₀ _ => by
                simp only [Q]; split_ifs
                · exact Finset.sum_comm
                · simp
          _ = ∑ y₁, ∑ e₁₀, Q m h y₂ y₁ r₁ e₁₀ := Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    rw [hLHS_Q]
    -- Evaluate RHS similarly, noticing each `v_out` produces the same sum.
    have hRHS_eq : ∀ y₂ : TC.Dat k,
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u) ω‖ ^ 2 =
          (2 ^ k : ℝ) * ∑ h : Fin 2, ∑ m : P.Mem, ∑ y₁ : TC.Dat k, ∑ r₁ : LC.Ref k,
            ∑ e₁₀ : LowEnv P k κ, Q m h y₂ y₁ r₁ e₁₀ := by
      intro y₂
      rw [hsum_refY_r]
      rw [hx_split _ (fun x_out hne => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y₁ _ =>
        Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by
          have hz : (LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u)
              ((x_out, m), (y₁, r₁), e₁) = 0 := by
            rw [Matrix.mulVec, dotProduct, hsum_refY]
            simp only [LC.liftRun_apply, toRefY_apply, embedY]
            refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
              Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun r₂ _ =>
                Finset.sum_eq_zero fun e₂ _ => ?_
            by_cases hxm : (x_out, m) = (x', m')
            · rcases Prod.mk.inj hxm with ⟨rfl, rfl⟩
              rw [if_pos rfl]
              by_cases hy : y' = y₂
              · subst hy; rw [if_pos rfl]
                by_cases htag : isSlotTagP P t (e₂ t) = true
                · obtain ⟨j₂, v₂, he₂⟩ := (htag_iff e₂).mp htag
                  rw [hu_tagP x_out m r₂ e₂ j₂ v₂ he₂]
                  cases hxout : S_sec.e x_out with
                  | inr z => simp
                  | inl p =>
                    rcases p with ⟨pa, h, v'⟩
                    cases pa <;> try simp
                    exact absurd (by apply S_sec.e.injective; simp [hxout, TC.Sectors.lvl]) (hne h v')
                · have hf : isSlotTagP P t (e₂ t) = false := Bool.eq_false_iff.mpr htag
                  rw [hMY_r_zero _ _ hf, zero_mul]
              · rw [if_neg hy, mul_zero]
            · simp [hxm]
          simp [hz])]
      have hterm : ∀ (h : Fin 2) (v_out : TC.Dat k) (m : P.Mem) (y₁ : TC.Dat k) (r₁ : LC.Ref k),
          ∑ e₁ : LowEnv P k κ,
            ‖(LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u)
              ((S_sec.lvl .one h v_out, m), (y₁, r₁), e₁)‖ ^ 2 =
          ∑ e₁₀ : LowEnv P k κ, Q m h y₂ y₁ r₁ e₁₀ := by
        intro h v_out m y₁ r₁
        rw [hsum_tagP_env _ (fun e₁ hf => by
          have hz : (LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u)
              ((S_sec.lvl .one h v_out, m), (y₁, r₁), e₁) = 0 := by
            rw [Matrix.mulVec, dotProduct, hsum_refY]
            simp only [LC.liftRun_apply, toRefY_apply]
            refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
              Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun r₂ _ =>
                Finset.sum_eq_zero fun e₂ _ => ?_
            split_ifs
            · rw [hMY_l_zero _ _ hf, zero_mul]
            · simp
          simp [hz])]
        refine Finset.sum_congr rfl fun e₁₀ _ => ?_
        simp only [Q]
        split_ifs with he10
        · have hinner_v : ∀ (j₁ v₁ : TC.Dat k),
              (LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u)
                ((S_sec.lvl .one h v_out, m), (y₁, r₁),
                  Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₁)))) =
              if v₁ = v_out then
                ∑ r₂ : LC.Ref k, ∑ e₂₀ : LowEnv P k κ, if e₂₀ t = none then ∑ j₂ : TC.Dat k,
                  MY (y₁, r₁, Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))))
                    (y₂, r₂, Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀)))) *
                  f (m, r₂, e₂₀, h, j₂) else 0
              else 0 := by
            intro j₁ v₁
            set e₁ := Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₁)))
            have he₁ : e₁ t = some (slotLab P t (.tagP j₁ v₁)) := Function.update_self ..
            rw [Matrix.mulVec, dotProduct, hsum_refY]
            simp only [LC.liftRun_apply, toRefY_apply, embedY]
            rw [Finset.sum_eq_single (S_sec.lvl .one h v_out)]
            · rw [Finset.sum_eq_single m]
              · rw [Finset.sum_eq_single y₂]
                · simp only [if_true]
                  by_cases hv : v₁ = v_out
                  · rw [if_pos hv]
                    refine Finset.sum_congr rfl fun r₂ _ => ?_
                    rw [hsum_tagP_env_c _ (fun e₂ hf => by simp [hMY_r_zero (y₁, r₁, e₁) (y₂, r₂, e₂) hf])]
                    refine Finset.sum_congr rfl fun e₂₀ _ => ?_
                    split_ifs with he20
                    · refine Finset.sum_congr rfl fun j₂ _ => ?_
                      rw [Finset.sum_eq_single v_out]
                      · set e₂ := Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v_out)))
                        have he₂ : e₂ t = some (slotLab P t (.tagP j₂ v_out)) := Function.update_self ..
                        dsimp only [MY]
                        rw [LAppNormLowAux.MY_entry_change_slotOut P π hθ hlam D₀ E₀ H hS
                            y₁ y₂ r₁ r₂ e₁ e₂ j₁ j₂ v₁ v_out v₀ he₁ he₂,
                          if_pos hv,
                          hu_tagP (S_sec.lvl .one h v_out) m r₂ e₂ j₂ v_out he₂]
                        simp only [TC.Sectors.lvl, Equiv.apply_symm_apply, if_true,
                          show Function.update e₁ t (some (slotLab P t (.tagP j₁ v₀))) =
                            Function.update e₁₀ t (some (slotLab P t (.tagP j₁ v₀))) from Function.update_idem ..,
                          show Function.update e₂ t (some (slotLab P t (.tagP j₂ v₀))) =
                            Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₀))) from Function.update_idem ..,
                          show Function.update e₂ t none = e₂₀ by
                            rw [Function.update_idem, Function.update_eq_self_iff.mpr he20.symm]]
                      · intro v₂ _ hne
                        set e₂ := Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₂)))
                        have he₂ : e₂ t = some (slotLab P t (.tagP j₂ v₂)) := Function.update_self ..
                        rw [hu_tagP (S_sec.lvl .one h v_out) m r₂ e₂ j₂ v₂ he₂]
                        simp [TC.Sectors.lvl, hne.symm]
                      · intro h0; exact absurd (Finset.mem_univ _) h0
                    · simp
                  · rw [if_neg hv]
                    refine Finset.sum_eq_zero fun r₂ _ => ?_
                    rw [hsum_tagP_env_c _ (fun e₂ hf => by simp [hMY_r_zero (y₁, r₁, e₁) (y₂, r₂, e₂) hf])]
                    refine Finset.sum_eq_zero fun e₂₀ _ => ?_
                    split_ifs with he20
                    · refine Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
                      set e₂ := Function.update e₂₀ t (some (slotLab P t (.tagP j₂ v₂)))
                      have he₂ : e₂ t = some (slotLab P t (.tagP j₂ v₂)) := Function.update_self ..
                      by_cases hv2 : v₂ = v_out
                      · subst hv2
                        dsimp only [MY]
                        rw [LAppNormLowAux.MY_entry_change_slotOut P π hθ hlam D₀ E₀ H hS
                            y₁ y₂ r₁ r₂ e₁ e₂ j₁ j₂ v₁ v₂ v₀ he₁ he₂,
                          if_neg hv, zero_mul]
                      · rw [hu_tagP (S_sec.lvl .one h v_out) m r₂ e₂ j₂ v₂ he₂]
                        simp [TC.Sectors.lvl, Ne.symm hv2]
                    · simp
                · intro y' _ hne; exact Finset.sum_eq_zero fun r₂ _ =>
                    Finset.sum_eq_zero fun e₂ _ => by simp [hne]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro m' _ hne; exact Finset.sum_eq_zero fun y' _ =>
                  Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun e₂ _ => by simp [Ne.symm hne]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro x' _ hne; exact Finset.sum_eq_zero fun m' _ =>
                Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun r₂ _ =>
                  Finset.sum_eq_zero fun e₂ _ => by simp [Ne.symm hne]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single v_out]
          · rw [hinner_v j₁ v_out, if_pos rfl]
          · intro v₁ _ hne; rw [hinner_v j₁ v₁, if_neg hne, norm_zero, zero_pow two_ne_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [← Finset.mul_sum]
    have hR_sum : ∑ y₂ : TC.Dat k, ∑ ω, ‖(LC.liftRun P (toRefY P k κ MY) *ᵥ embedY P k κ y₂ u) ω‖ ^ 2 =
        (2 ^ k : ℝ) * ∑ y₂ : TC.Dat k, ∑ h : Fin 2, ∑ m : P.Mem, ∑ y₁ : TC.Dat k, ∑ r₁ : LC.Ref k,
          ∑ e₁₀ : LowEnv P k κ, Q m h y₂ y₁ r₁ e₁₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y₂ _ => hRHS_eq y₂
    simp_rw [← Finset.mul_sum]
    rw [hR_sum]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
  exact hLHS

end ReplaceY

/-! ### Orthogonality over `t`, `[L23]` (`norm_test_prefix`, `norm_test`), and `norm_M_le` -/

section MainBounds

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Distinct outward slots `t₁ ≠ t₂` are orthogonal for local runs without insertions at
`j ≥ max t₁ t₂` (fresh `O_{t}` centering). -/
theorem BHt_orthogonal (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) {t₁ t₂ : Fin P.L} (hne : t₁ ≠ t₂)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (LowOmega P k κ))}
    (h₁ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₁ j = none)
    (h₂ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₂ j = none)
    (hl₁ : LC.InsLocal P ins₁) (hl₂ : LC.InsLocal P ins₂)
    (ψ₁ ψ₂ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    star (LC.lift P (BHt P k κ π θ lam D₀ E₀ H t₁) *ᵥ LC.runWith P VA VB ins₁ ψ₁) ⬝ᵥ
      (LC.lift P (BHt P k κ π θ lam D₀ E₀ H t₂) *ᵥ LC.runWith P VA VB ins₂ ψ₂) = 0 := by
  intro VA VB
  have hA : VAᴴ * VA = 1 := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB : VBᴴ * VB = 1 := LC.boxB1_iso S_sec hpB hηB hr ϕ
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    LC.lift_conjTranspose, ← LC.lift_mul, (BHt_isHermitian P π hθ hlam D₀ E₀ H t₁).eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmax : max t₁ t₂ = t₂ := max_eq_right hlt.le
    have hsupp : LC.SuppLE (t₂ : ℕ) (BHt P k κ π θ lam D₀ E₀ H t₁ * BHt P k κ π θ lam D₀ E₀ H t₂) :=
      ((BHt_suppLE P π hθ hlam D₀ E₀ H t₁).mono (Nat.succ_le_succ hlt.le)).mul
        (BHt_suppLE P π hθ hlam D₀ E₀ H t₂)
    have hcent : LC.CenteredTest P VA VB t₂
        (BHt P k κ π θ lam D₀ E₀ H t₁ * BHt P k κ π θ lam D₀ E₀ H t₂) :=
      (BHt_centered P S_sec pA ηA pB ηB r ϕ π θ lam D₀ E₀ H t₂).mul_left
        ((BHt_suppLE P π hθ hlam D₀ E₀ H t₁).mono hlt)
    exact LC.test_last P VA VB hA hB hsupp hcent
      (fun j hj => h₁ j (hmax.symm ▸ hj)) (fun j hj => h₂ j (hmax.symm ▸ hj)) hl₂ ψ₁ ψ₂
  · have hmax : max t₁ t₂ = t₁ := max_eq_left hgt.le
    have hsupp : LC.SuppLE (t₁ : ℕ) (BHt P k κ π θ lam D₀ E₀ H t₁ * BHt P k κ π θ lam D₀ E₀ H t₂) :=
      (BHt_suppLE P π hθ hlam D₀ E₀ H t₁).mul
        ((BHt_suppLE P π hθ hlam D₀ E₀ H t₂).mono (Nat.succ_le_succ hgt.le))
    have hcent₁ : LC.CenteredTest P VA VB t₁ (BHt P k κ π θ lam D₀ E₀ H t₁) :=
      BHt_centered P S_sec pA ηA pB ηB r ϕ π θ lam D₀ E₀ H t₁
    have hcent : LC.CenteredTest P VA VB t₁
        (BHt P k κ π θ lam D₀ E₀ H t₁ * BHt P k κ π θ lam D₀ E₀ H t₂) :=
      hcent₁.mul_right ((BHt_suppLE P π hθ hlam D₀ E₀ H t₂).mono hgt)
    exact LC.test_last P VA VB hA hB hsupp hcent
      (fun j hj => h₁ j (hmax.symm ▸ hj)) (fun j hj => h₂ j (hmax.symm ▸ hj)) hl₂ ψ₁ ψ₂

namespace LAppNormLowAux

private theorem sum_normSq_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι) (v : ι → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hle : Mᴴ * M ≤ ((‖M‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix ι) :=
    TC.conjTranspose_mul_self_le M
  have hpsd := Matrix.le_iff.mp hle
  have hre := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, LC.LCPurifiedAux.star_dotProduct_self,
    Complex.ofReal_re] at hre
  have hlhs : (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re = ∑ i, ‖(M *ᵥ v) i‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
  linarith

private theorem sum_normSq_lift_toRefY_mulVec_le (M : CMatrix (RefEnvYCfg P k κ))
    (v : LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ) :
    ∑ ω, ‖(LC.lift P (toRefY P k κ M) *ᵥ v) ω‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
  refine (sum_normSq_mulVec_le _ v).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h1 : ‖LC.lift P (toRefY P k κ M)‖ ≤ ‖toRefY P k κ M‖ := TC.norm_one_kronecker_le _
  have h2 : ‖toRefY P k κ M‖ = ‖M‖ := by
    have heq : toRefY P k κ M = Matrix.reindex (refEnvYEquiv P k κ) (refEnvYEquiv P k κ) M := rfl
    rw [heq]; exact TC.norm_reindex (refEnvYEquiv P k κ) (refEnvYEquiv P k κ) M
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans_eq h2) 2

private theorem outRefOp_kron_one_mul_lift_eq (T : CMatrix (Fin 2 × Fin D))
    (X : CMatrix (LC.Ref k × LowEnv P k κ)) :
    LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (T ⊗ₖ (1 : CMatrix (LC.Ref k))) * LC.lift P X =
      LC.lift P X * LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (T ⊗ₖ (1 : CMatrix (LC.Ref k))) := by
  have hT : LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (T ⊗ₖ (1 : CMatrix (LC.Ref k))) =
      (T ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
    ext ω ω'
    rw [LC.outRefOp_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
      by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]
  rw [hT, LC.lift, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

private theorem outRefOp_one_eq :
    LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (1 : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) = 1 := by
  ext ⟨⟨o, z⟩, r, e⟩ ⟨⟨o', z'⟩, r', e'⟩
  simp only [LC.outRefOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z = z' <;> by_cases h2 : e = e' <;> by_cases h3 : o = o' <;>
    by_cases h4 : r = r' <;> simp [h1, h2, h3, h4]

private theorem outRefOp_mem_unitary_eq {U : CMatrix ((Fin 2 × Fin D) × LC.Ref k)}
    (hU : U ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ) :
    (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) U)ᴴ *
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) U = 1 := by
  rw [LC.outRefOp_conjTranspose, LC.outRefOp_mul]
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [h1, outRefOp_one_eq]

private theorem norm_outRefOp_mulVec_le_eq (O : CMatrix ((Fin 2 × Fin D) × LC.Ref k))
    (v : LowOmegaOut P k κ → ℂ) :
    ∑ ω, ‖(LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O *ᵥ v) ω‖ ^ 2 ≤
      ‖O‖ ^ 2 * ∑ ω, ‖v ω‖ ^ 2 := by
  let e : (P.Junk × LowEnv P k κ) × ((Fin 2 × Fin D) × LC.Ref k) ≃ LowOmegaOut P k κ :=
    { toFun := fun p => ((p.2.1, p.1.1), p.2.2, p.1.2)
      invFun := fun ω => ((ω.1.2, ω.2.2), (ω.1.1, ω.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∀ g : LowOmegaOut P k κ → ℝ,
      ∑ ω, g ω = ∑ ze : P.Junk × LowEnv P k κ, ∑ p : (Fin 2 × Fin D) × LC.Ref k, g (e (ze, p)) :=
    fun g => (e.sum_comp g).symm.trans (Fintype.sum_prod_type _)
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ze _ => ?_
  have hrow : ∀ p : (Fin 2 × Fin D) × LC.Ref k,
      (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O *ᵥ v) (e (ze, p)) =
        (O *ᵥ fun p' => v (e (ze, p'))) p := fun p => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.sum_comp (fun ω' => LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) O (e (ze, p)) ω' * v ω'),
      Fintype.sum_prod_type, Finset.sum_eq_single ze]
    · simp [e, LC.outRefOp_apply]
    · intro ze' _ hne; refine Finset.sum_eq_zero fun p' _ => ?_
      have : ¬ (ze.1 = ze'.1 ∧ ze.2 = ze'.2) := fun ⟨a, b⟩ => hne (Prod.ext a.symm b.symm)
      simp [e, LC.outRefOp_apply, this]
    · intro h; exact absurd (Finset.mem_univ ze) h
  simp_rw [hrow]
  exact TC.sum_norm_sq_mulVec_le O (fun p' => v (e (ze, p')))

private theorem sum_normSq_sum_of_orth {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : Finset α) (f : α → ι → ℂ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → star (f a) ⬝ᵥ f b = 0) :
    ∑ i, ‖(∑ a ∈ s, f a) i‖ ^ 2 = ∑ a ∈ s, ∑ i, ‖f a i‖ ^ 2 := by
  have h : star (∑ a ∈ s, f a) ⬝ᵥ (∑ b ∈ s, f b) = ∑ a ∈ s, star (f a) ⬝ᵥ f a := by
    rw [star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [dotProduct_sum, Finset.sum_eq_single a]
    · intro b hb hne; exact horth a ha b hb hne.symm
    · intro h0; exact absurd ha h0
  rw [LC.LCPurifiedAux.star_dotProduct_self] at h
  simp_rw [LC.LCPurifiedAux.star_dotProduct_self, ← Complex.ofReal_sum] at h
  exact_mod_cast h

end LAppNormLowAux

/-- **Prefix version of `[L23]`** (`weights.tex` line 265, used by `LAppDerivLow` case `i > t`):
for any cutoff `τ : ℕ` and traceless Pauli `H ≠ 0`,
`N² ‖(∑_{t < τ} B_{H t}) v(τ)‖₂² ≤ ((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²`. -/
theorem norm_test_prefix (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    {H : LC.PIdx k} (hH : H ≠ 0) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (τ : ℕ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    (4 ^ k : ℝ) ^ 2 *
      ∑ ω, ‖(LC.liftRun P (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => (t : ℕ) < τ),
          BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.history P VA VB ψ τ) ω‖ ^ 2 ≤
      (1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
  intro VA VB
  have hA : VAᴴ * VA = 1 := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB : VBᴴ * VB = 1 := LC.boxB1_iso S_sec hpB hηB hr ϕ
  let T : Finset (Fin P.L) := Finset.univ.filter fun t : Fin P.L => (t : ℕ) < τ ∧ t ∈ slotSet P π
  have hsum_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => (t : ℕ) < τ),
      BHt P k κ π θ lam D₀ E₀ H t = ∑ t ∈ T, BHt P k κ π θ lam D₀ E₀ H t := by
    symm; refine Finset.sum_subset (fun t ht => by
      have := (Finset.mem_filter.mp ht).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1⟩)
      fun t ht hnot => ?_
    have hlt := (Finset.mem_filter.mp ht).2
    have hnout : t ∉ slotSet P π := fun hmem => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hmem⟩)
    exact BHt_eq_zero_of_notMem P π θ lam D₀ E₀ H hnout
  set Bsum := ∑ t ∈ T, BHt P k κ π θ lam D₀ E₀ H t
  have hBsum_supp : LC.SuppLT τ Bsum :=
    LC.SuppLT.sum T fun t ht =>
      (BHt_suppLE P π hθ.le hlam.le D₀ E₀ H t).mono (Finset.mem_filter.mp ht).2.1
  -- Step 1: pass from time `τ` to `final`.
  have hstep1 : ∑ ω, ‖(LC.liftRun P Bsum *ᵥ LC.history P VA VB ψ τ) ω‖ ^ 2 =
      ∑ ω, ‖(LC.lift P Bsum *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 := by
    have key : star (LC.liftRun P Bsum *ᵥ LC.history P VA VB ψ τ) ⬝ᵥ
        (LC.liftRun P Bsum *ᵥ LC.history P VA VB ψ τ) =
        star (LC.lift P Bsum *ᵥ LC.final P VA VB ψ) ⬝ᵥ
        (LC.lift P Bsum *ᵥ LC.final P VA VB ψ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        LC.liftRun_conjTranspose, ← LC.liftRun_mul,
        ← LC.cancel_backwards_final P VA VB hA hB (hBsum_supp.conjTranspose.mul hBsum_supp) ψ ψ,
        LC.lift_mul, ← LC.lift_conjTranspose, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self] at key
    exact_mod_cast key
  -- Step 2: orthogonality over `t ∈ T`.
  have hstep2 : ∑ ω, ‖(LC.lift P Bsum *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 =
      ∑ t ∈ T, ∑ ω, ‖(LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 := by
    have hlin : LC.lift P Bsum *ᵥ LC.final P VA VB ψ =
        ∑ t ∈ T, LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ := by
      change ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ Bsum) *ᵥ _ = _
      have hkr : (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ Bsum =
          ∑ t ∈ T, LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [LC.lift, Bsum, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hkr, Matrix.sum_mulVec]
    rw [hlin]
    refine LAppNormLowAux.sum_normSq_sum_of_orth T _ fun t₁ _ t₂ _ hne => ?_
    exact BHt_orthogonal P S_sec hpA hηA hpB hηB hr ϕ π hθ.le hlam.le D₀ E₀ H hne
      (ins₁ := fun _ => none) (ins₂ := fun _ => none)
      (fun _ _ => rfl) (fun _ _ => rfl) (LC.insLocal_none P) (LC.insLocal_none P) ψ ψ
  -- Step 3–6: for each `t ∈ T`, pass back to `t+1`, replace `O_t` by `Y`, apply `LC.prefix_ineq`.
  let ψy : TC.Dat k → (Fin 2 × Fin D) × (TC.Dat k × LC.Ref k) → ℂ :=
    fun y p => if p.2.1 = y then ψ (p.1, p.2.2) else 0
  let uy : TC.Dat k → LC.OmegaOut P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
    fun y => LC.lift P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H P.L)) *ᵥ LC.final P VA VB (ψy y)
  have hterm : ∀ t ∈ T,
      (4 ^ k : ℝ) ^ 2 *
        ∑ ω, ‖(LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 ≤
      (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          uy y) ω‖ ^ 2 := by
    intro t ht
    have ht_out : t ∈ slotSet P π := (Finset.mem_filter.mp ht).2.2
    have hBt_supp := BHt_suppLE (k := k) (κ := κ) P π hθ.le hlam.le D₀ E₀ H t
    -- Back to time `t + 1`.
    have hback : ∑ ω, ‖(LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 =
        ∑ ω, ‖(LC.liftRun P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ
          (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) ω‖ ^ 2 := by
      have key : star (LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) ⬝ᵥ
          (LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) =
          star (LC.liftRun P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.history P VA VB ψ ((t : ℕ) + 1)) ⬝ᵥ
          (LC.liftRun P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.history P VA VB ψ ((t : ℕ) + 1)) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.lift_conjTranspose, ← LC.lift_mul,
          LC.cancel_backwards_final P VA VB hA hB (hBt_supp.suppLT.conjTranspose.mul hBt_supp.suppLT) ψ ψ,
          LC.liftRun_mul, ← LC.liftRun_conjTranspose, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      have hmid : ∑ ω, ‖(LC.liftRun P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ
            LC.history P VA VB ψ ((t : ℕ) + 1)) ω‖ ^ 2 =
          ∑ ω, ‖(LC.liftRun P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) ω‖ ^ 2 := by
        rw [LC.history_succ P VA VB ψ t.isLt, Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun,
          ← Matrix.mulVec_mulVec]
        exact LC.LCHistoryAAux.sum_normSq_mulVec_of_isometry _ (LC.midOp_isometry P t) _
      rw [← hmid]
      rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self] at key
      exact_mod_cast key
    rw [hback]
    have hBH_eq : BHtSet P k κ π θ lam D₀ E₀ H ((slotSet P (!π)).filter (· < t)) t =
        BHt P k κ π θ lam D₀ E₀ H t := by
      simp only [BHt, BHtSet, if_pos ht_out, Finset.filter_filter]
      congr 2; ext s; simp
    have hLHS_eq := normSq_liftRun_BHtSet_eq_auxY P S_sec pA ηA pB ηB r ϕ π hθ.le hlam.le D₀ E₀ H
      ht_out (S := (slotSet P (!π)).filter (· < t)) (Finset.Subset.refl _)
      (LC.blankProj_mulVec_history P VA VB ψ le_rfl)
    rw [hBH_eq] at hLHS_eq
    rw [hLHS_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    -- Reinsert `midOp t`, use `embedY_history`, then apply `LC.prefix_ineq`.
    have hLH_eq : LHAux P k κ π lam E₀ H ((slotSet P (!π)).filter (· < t)) =
        LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1) := by
      rw [LHAuxLt_succ P π lam E₀ H t.isLt]
      have hnot : t ∉ slotSet P (!π) := fun hmem =>
        ne_of_mem_slotSet_ne (by cases π <;> decide) ht_out hmem rfl
      rw [if_neg hnot, add_zero, LHAuxLt]; rfl
    have hreinsert :
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
            LHAux P k κ π lam E₀ H ((slotSet P (!π)).filter (· < t)))) *ᵥ
          embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) ω‖ ^ 2 =
        ∑ ω, ‖(LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
          (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1))) *ᵥ
            LC.history P VA VB (ψy y) ((t : ℕ) + 1))) ω‖ ^ 2 := by
      rw [hLH_eq, toRefY_mul, LC.liftRun_mul, ← Matrix.mulVec_mulVec]
      have hmid_eq : embedY P k κ y (LC.history P VA VB ψ ((t : ℕ) + 1)) =
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
            embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t) := by
        rw [LC.history_succ P VA VB ψ t.isLt]
        generalize LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t = u
        funext ⟨a, ⟨y', r'⟩, e⟩
        simp only [embedY, Matrix.mulVec, dotProduct, LC.midOp,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases hy : y' = y
        · rw [if_pos hy]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          dsimp only; simp_rw [Fin.eta]
          trans ∑ q : LC.Ref k × LowEnv P k κ,
              (P.mid t a a' * if r' = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
          · exact Finset.sum_congr rfl fun q _ => by
              rw [show (if (r', e) = q then (1 : ℂ) else 0) = if r' = q.1 ∧ e = q.2 then 1 else 0 from
                if_congr Prod.ext_iff rfl rfl]
          calc ∑ q : LC.Ref k × LowEnv P k κ,
                  (P.mid t a a' * if r' = q.1 ∧ e = q.2 then 1 else 0) * u (a', q)
              = ∑ r'' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid t a a' * if r' = r'' ∧ e = e' then 1 else 0) * u (a', r'', e') :=
                    Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
                      (P.mid t a a' * if r' = q.1 ∧ e = q.2 then 1 else 0) * u (a', q))
            _ = ∑ y'' : TC.Dat k, ∑ r'' : LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid t a a' * if (y' = y'' ∧ r' = r'') ∧ e = e' then 1 else 0) *
                    (if y'' = y then u (a', r'', e') else 0) := by
                  symm; rw [Finset.sum_eq_single y]
                  · simp [hy]
                  · intro y'' _ hy''; exact Finset.sum_eq_zero fun r'' _ =>
                      Finset.sum_eq_zero fun e' _ => by simp [hy'']
                  · intro h0; exact absurd (Finset.mem_univ _) h0
            _ = ∑ qr : TC.Dat k × LC.Ref k, ∑ e' : LowEnv P k κ,
                  (P.mid t a a' * if (y', r') = qr ∧ e = e' then 1 else 0) *
                    (if qr.1 = y then u (a', qr.2, e') else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun qr : TC.Dat k × LC.Ref k =>
                    ∑ e' : LowEnv P k κ,
                      (P.mid t a a' * if (y', r') = qr ∧ e = e' then 1 else 0) *
                        (if qr.1 = y then u (a', qr.2, e') else 0))).trans ?_
                  refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun r'' _ =>
                    Finset.sum_congr rfl fun e' _ => by simp [Prod.mk.injEq]
            _ = ∑ q : (TC.Dat k × LC.Ref k) × LowEnv P k κ,
                  (P.mid t a a' * if ((y', r'), e) = q then 1 else 0) *
                    (if q.1.1 = y then u (a', q.1.2, q.2) else 0) := by
                  symm
                  refine (Fintype.sum_prod_type (fun q : (TC.Dat k × LC.Ref k) × LowEnv P k κ =>
                    (P.mid t a a' * if ((y', r'), e) = q then 1 else 0) *
                      (if q.1.1 = y then u (a', q.1.2, q.2) else 0))).trans ?_
                  refine Finset.sum_congr rfl fun qr _ => Finset.sum_congr rfl fun e' _ => by
                    simp [Prod.mk.injEq]
        · rw [if_neg hy]; symm
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases h1 : ω.2.1.1 = y
          · have h2 : ((y', r'), e) ≠ ω.2 := fun hp =>
              hy ((congrArg (Prod.fst ∘ Prod.fst) hp).trans h1)
            simp [h1, h2]
          · simp [h1]
      rw [← embedY_history P VA VB y ψ ((t : ℕ) + 1), hmid_eq]
      have hmv1 : LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1))) *ᵥ
            (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) =
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
            (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) := by
        rw [Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
      have h1 : LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
              (LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1))) *ᵥ
                embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t))) =
          LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
            ((LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *
              LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1)))) *ᵥ
              embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t)) := by
        calc _ = (LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *
                LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t) *ᵥ _ :=
              Matrix.mulVec_mulVec _ _ _
          _ = (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *
                LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t))) *ᵥ _ := by
              rw [← LC.midOp_mul_liftRun]
          _ = LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ
                (LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ _) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = _ := by congr 1; exact Matrix.mulVec_mulVec _ _ _
      rw [hmv1, h1, Matrix.mulVec_mulVec]
      exact (LC.LCHistoryAAux.sum_normSq_mulVec_of_isometry
        (LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t)
        (LC.midOp_isometry P t)
        ((LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *
          LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H ((t : ℕ) + 1)))) *ᵥ
          embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ LC.history P VA VB ψ t))).symm
    rw [hreinsert]
    let z : ℕ → LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
      fun s => LC.liftRun P (toRefY P k κ (LHAuxLt P k κ π lam E₀ H s)) *ᵥ LC.history P VA VB (ψy y) s
    let w : Fin P.L → LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ :=
      fun s => LC.liftRun P (toRefY P k κ
        (if s ∈ slotSet P (!π) then
          (refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s
        else 0)) *ᵥ (LC.slotOp P (TC.Dat k × LC.Ref k) VA VB s *ᵥ LC.history P VA VB (ψy y) s)
    have hp := LC.prefix_ineq P VA VB hA hB (toRefY_one_kron_BtEnv_suppLE P π hθ.le D₀ t)
      z w
      (fun s _ => by
        simp only [z, w, LHAuxLt_succ P π lam E₀ H s.isLt, toRefY_add, LC.liftRun_add,
          LC.history_succ P VA VB (ψy y) s.isLt, Matrix.add_mulVec, Matrix.mulVec_add, Fin.eta]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec]
          congr 1
          rw [Matrix.mulVec_mulVec,
            LC.liftRun_mul_slotOp P VA VB (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H s) le_rfl,
            ← Matrix.mulVec_mulVec]
        · rw [Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun, ← Matrix.mulVec_mulVec])
      (fun s _ => by
        simp only [w]
        split_ifs with hs
        · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hc := toRefY_pauli_mul_WsAux_centered P S_sec pA ηA pB ηB r ϕ π lam E₀ hH s
          rw [hc, Matrix.zero_mulVec]
        · rw [toRefY_zero, LC.liftRun_zero, Matrix.zero_mulVec, Matrix.mulVec_zero])
      (fun s _ =>
        ((LC.history_blankFrom P VA VB (ψy y) s).liftRun_mulVec
          (toRefY_LHAuxLt_suppLT P π hlam.le E₀ H s)) s le_rfl)
      t.isLt
    have hpost : LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ z P.L = uy y := by
      simp only [z, uy, LC.final_def, Matrix.mulVec_mulVec, LC.postOp_mul_liftRun]
    rwa [hpost] at hp
  -- Step 7–8: swap sums, apply `sum_BtEnv_sq_le`, `LH_norm_le_lt`, `final_norm`, and cancel `2^k`.
  rw [hsum_eq, hstep1, hstep2, Finset.mul_sum]
  calc ∑ t ∈ T, (4 ^ k : ℝ) ^ 2 *
          ∑ ω, ‖(LC.lift P (BHt P k κ π θ lam D₀ E₀ H t) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2
      ≤ ∑ t ∈ T, (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            uy y) ω‖ ^ 2 := Finset.sum_le_sum hterm
    _ = (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k, ∑ t ∈ T,
          ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
            uy y) ω‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          (1 + θ) / θ * ∑ ω, ‖uy y ω‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
        have hsum_sq_eq : ∑ t ∈ T,
              ∑ ω, ‖(LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
                uy y) ω‖ ^ 2 =
            (star (uy y) ⬝ᵥ (LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
              ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *ᵥ uy y)).re := by
          have hkr : (1 : CMatrix (TC.Dat k)) ⊗ₖ
              ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t =
              ∑ t ∈ T, ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)ᴴ *
                ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) := by
            have hsq : ∀ t, ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)ᴴ *
                ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) =
                (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) := fun t => by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                (BtEnv_posSemidef P π hθ.le D₀ t).isHermitian.eq,
                ← Matrix.mul_kronecker_mul, Matrix.mul_one]
            simp_rw [hsq]
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
          have hl : LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
                ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) =
              ∑ t ∈ T, (LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)))ᴴ *
                LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) := by
            rw [hkr, toRefY_sum]
            have hsum_lift : ∀ (s : Finset (Fin P.L)) (f : Fin P.L → CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ)),
                LC.lift P (∑ t ∈ s, f t) = ∑ t ∈ s, LC.lift P (f t) := fun s f => by
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              simp [LC.lift, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
            rw [hsum_lift]
            refine Finset.sum_congr rfl fun t _ => by
              rw [toRefY_mul, toRefY_conjTranspose, LC.lift_mul, LC.lift_conjTranspose]
          rw [hl, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
            LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re]
        rw [hsum_sq_eq]
        have hT_sub : T ⊆ slotSet P π := fun t ht => (Finset.mem_filter.mp ht).2.2
        have hle_B : ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t ≤
            (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun t _ _ => ?_).trans
            (sum_BtEnv_sq_le P π hθ hD)
          have hH := (BtEnv_posSemidef (k := k) (κ := κ) P π hθ.le D₀ t).isHermitian.eq
          have hps : (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t).PosSemidef := by
            simpa [hH] using Matrix.posSemidef_conjTranspose_mul_self (BtEnv P k κ π θ D₀ t)
          exact Matrix.nonneg_iff_posSemidef.mpr hps
        have hpsd_lift : ((((1 + θ) / θ : ℝ) : ℂ) • 1 -
            LC.lift P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
              ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t))).PosSemidef := by
          have h1 : ((((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) -
              (1 : CMatrix (TC.Dat k)) ⊗ₖ ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t).PosSemidef := by
            have heq : (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) -
                (1 : CMatrix (TC.Dat k)) ⊗ₖ ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t =
                (1 : CMatrix (TC.Dat k)) ⊗ₖ ((((1 + θ) / θ : ℝ) : ℂ) • 1 -
                  ∑ t ∈ T, BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) := by
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              by_cases ha : a₁ = a₂ <;> simp [ha, Matrix.kroneckerMap_apply, Matrix.one_apply]
            rw [heq]; exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hle_B)
          have h2 := h1.submatrix (refEnvYEquiv P k κ).symm
          have h3 := Matrix.PosSemidef.one (n := (Fin 2 × Fin D) × P.Junk) (R := ℂ) |>.kronecker h2
          convert h3 using 1
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            LC.lift, Matrix.kroneckerMap_apply, toRefY, Matrix.submatrix_apply]
          by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, mul_sub]
        have hre := (Complex.nonneg_iff.mp (hpsd_lift.dotProduct_mulVec_nonneg (uy y))).1
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
          LC.LCPurifiedAux.star_dotProduct_self, Complex.ofReal_re] at hre
        linarith
    _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
          (1 + θ) / θ * ((2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        have h1 := LAppNormLowAux.sum_normSq_lift_toRefY_mulVec_le P
          (LHAuxLt P k κ π lam E₀ H P.L) (LC.final P VA VB (ψy y))
        have h2 : ‖LHAuxLt P k κ π lam E₀ H P.L‖ ^ 2 ≤ (2 * (1 + lam) / lam) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (LH_norm_le_lt P π hlam hE H P.L) 2
        have hfn : ∑ ω, ‖LC.final P VA VB (ψy y) ω‖ ^ 2 = ∑ x, ‖ψy y x‖ ^ 2 :=
          LC.final_norm P VA VB hA hB (ψy y)
        have hψy : ∑ x, ‖ψy y x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · simp [ψy]
          · intro y' _ hy'; exact Finset.sum_eq_zero fun r' _ => by simp [ψy, hy']
          · intro h0; exact absurd (Finset.mem_univ _) h0
        exact h1.trans (by
          rw [hfn, hψy]
          exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = (1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul, mul_assoc]

/-- **Plan `norm_test`** (`[L23]`, `weights.tex` line 262): for any traceless Pauli `H ≠ 0`,
`N² ‖B_H v‖₂² ≤ ((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²`. -/
theorem norm_test (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    {H : LC.PIdx k} (hH : H ≠ 0) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    (4 ^ k : ℝ) ^ 2 *
      ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 ≤
      (1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
  intro VA VB
  have h := norm_test_prefix P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE hH ψ P.L
  have hfilt : Finset.univ.filter (fun t : Fin P.L => (t : ℕ) < P.L) = Finset.univ := by
    ext t; simp
  rw [hfilt] at h
  have heq : ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 =
      ∑ ω, ‖(LC.liftRun P (BH P k κ π θ lam D₀ E₀ H) *ᵥ LC.history P VA VB ψ P.L) ω‖ ^ 2 := by
    rw [LC.final_def, Matrix.mulVec_mulVec, ← LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec]
    exact LC.LCHistoryAAux.sum_normSq_mulVec_of_isometry
      (LC.postOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)) (LC.postOp_isometry P) _
  rw [heq]; exact h

/-- Low-range specialization of `norm_test`: `N² ‖B_H v‖₂² ≤ (32 / λ³) y` for `θ = outTheta LP π`
and `‖ψ‖₂² ≤ 1`. -/
theorem norm_test_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S_sec : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k (TC.Dat k))
    (π : Bool) {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    {H : LC.PIdx k} (hH : H ≠ 0) {ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 ≤ 1) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    (4 ^ k : ℝ) ^ 2 *
      ∑ ω, ‖(LC.lift P (BH P k (TC.Dat k) π (outTheta LP π) cs.lam D₀ E₀ H) *ᵥ
        LC.final P VA VB ψ) ω‖ ^ 2 ≤
      32 / cs.lam ^ 3 * outLen LP π := by
  have h1 := norm_test P S_sec hpA hηA hpB hηB hr ϕ π (outTheta_pos LP π) cs.lam_pos hD hE hH ψ
  have hθ : (1 + outTheta LP π) / outTheta LP π ≤ 2 / cs.lam * outLen LP π :=
    one_add_outTheta_div_le LP π
  have hlam : 2 * (1 + cs.lam) / cs.lam ≤ 4 / cs.lam :=
    div_le_div_of_nonneg_right (by linarith [cs.lam_le_one]) cs.lam_pos.le
  have hlam2 : (2 * (1 + cs.lam) / cs.lam) ^ 2 ≤ (4 / cs.lam) ^ 2 :=
    pow_le_pow_left₀ (by have := cs.lam_pos; positivity) hlam 2
  have hprod : (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2 ≤
      32 / cs.lam ^ 3 * outLen LP π := by
    calc (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2
        ≤ (2 / cs.lam * outLen LP π) * (4 / cs.lam) ^ 2 :=
          mul_le_mul hθ hlam2 (sq_nonneg _)
            (mul_nonneg (by have := cs.lam_pos; positivity) (outLen_pos LP π).le)
      _ = 32 / cs.lam ^ 3 * outLen LP π := by ring
  refine h1.trans ?_
  calc (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2
      ≤ (32 / cs.lam ^ 3 * outLen LP π) * 1 :=
        mul_le_mul hprod hψ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by have := cs.lam_pos; positivity) (outLen_pos LP π).le)
    _ = 32 / cs.lam ^ 3 * outLen LP π := mul_one _

/-- **Plan `norm_M_le`** (`[L23]`(5), `weights.tex` line 265): for any contractions `K H` and
unitary `C` acting on the output `Fin 2 × Fin D` only (matching `lowGen`, `lowCorr`, and
`TCInterfaces.LowTest2.Mtest`),
`‖∑_{H ≠ 0} (K_H ⊗ 1) B_H (C ⊗ 1)ᴴ v‖₂ ≤ √(((1+θ)/θ)(2(1+λ)/λ)² ‖ψ‖₂²)`. -/
theorem norm_M_le (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (K : {H : LC.PIdx k // H ≠ 0} → CMatrix (Fin 2 × Fin D)) (hK : ∀ H, ‖K H‖ ≤ 1)
    (C : CMatrix (Fin 2 × Fin D)) (hC : C ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    let w := (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (C ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
      LC.final P VA VB ψ
    Real.sqrt (∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (K H ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
          (LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w)) ω‖ ^ 2) ≤
      Real.sqrt ((1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2) := by
  intro VA VB w
  let R : ℝ := (1 + θ) / θ * (2 * (1 + lam) / lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2
  let u : {H : LC.PIdx k // H ≠ 0} → LowOmegaOut P k κ → ℂ := fun H =>
    LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (K H ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
      (LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w)
  have hC1_u : Cᴴ ⊗ₖ (1 : CMatrix (LC.Ref k)) ∈
      Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hCC : C * Cᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC
    rw [hCC, Matrix.one_kronecker_one]
  have hw_eq : w = LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (Cᴴ ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
      LC.final P VA VB ψ := by
    simp only [w, LC.outRefOp_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have hOC_iso : (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (Cᴴ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *
      LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (Cᴴ ⊗ₖ (1 : CMatrix (LC.Ref k))) = 1 :=
    LAppNormLowAux.outRefOp_mem_unitary_eq P hC1_u
  have hterm : ∀ H : {H : LC.PIdx k // H ≠ 0},
      ‖(WithLp.toLp 2 (u H) : EuclideanSpace ℂ (LowOmegaOut P k κ))‖ ≤
        (4 ^ k : ℝ)⁻¹ * Real.sqrt R := fun H => by
    have hsq : ∑ ω, ‖u H ω‖ ^ 2 ≤ ((4 ^ k : ℝ)⁻¹ * Real.sqrt R) ^ 2 := by
      have hK1 : ‖K H ⊗ₖ (1 : CMatrix (LC.Ref k))‖ ≤ 1 := (TC.norm_kronecker_one_le (K H)).trans (hK H)
      have h1 := LAppNormLowAux.norm_outRefOp_mulVec_le_eq P (K H ⊗ₖ (1 : CMatrix (LC.Ref k)))
        (LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w)
      have hK1_sq : ‖K H ⊗ₖ (1 : CMatrix (LC.Ref k))‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) hK1 2
      have h2 : ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w) ω‖ ^ 2 =
          ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 := by
        rw [hw_eq, Matrix.mulVec_mulVec, ← LAppNormLowAux.outRefOp_kron_one_mul_lift_eq P Cᴴ,
          ← Matrix.mulVec_mulVec]
        exact LC.LCHistoryAAux.sum_normSq_mulVec_of_isometry _ hOC_iso _
      have h3 := norm_test P S_sec hpA hηA hpB hηB hr ϕ π hθ hlam hD hE H.2 ψ
      have h4 : ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 ≤
          ((4 ^ k : ℝ) ^ 2)⁻¹ * R := by
        have hpos : (0 : ℝ) < (4 ^ k : ℝ) ^ 2 := by positivity
        exact (le_inv_mul_iff₀ hpos).mpr h3
      have hR0 : 0 ≤ R := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ ω, ‖u H ω‖ ^ 2
          ≤ ‖K H ⊗ₖ (1 : CMatrix (LC.Ref k))‖ ^ 2 *
              ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w) ω‖ ^ 2 := h1
        _ ≤ 1 * ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ w) ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hK1_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ ω, ‖(LC.lift P (BH P k κ π θ lam D₀ E₀ H.1) *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 := by
            rw [one_mul, h2]
        _ ≤ ((4 ^ k : ℝ) ^ 2)⁻¹ * R := h4
        _ = ((4 ^ k : ℝ)⁻¹ * Real.sqrt R) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hR0]
    have hnorm : ‖(WithLp.toLp 2 (u H) : EuclideanSpace ℂ (LowOmegaOut P k κ))‖ ^ 2 ≤
        ((4 ^ k : ℝ)⁻¹ * Real.sqrt R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact hsq
    exact le_of_sq_le_sq hnorm (by positivity)
  have hsum_eq : (WithLp.toLp 2 (∑ H : {H : LC.PIdx k // H ≠ 0}, u H) :
        EuclideanSpace ℂ (LowOmegaOut P k κ)) =
      ∑ H : {H : LC.PIdx k // H ≠ 0}, WithLp.toLp 2 (u H) := by
    ext ω; simp
  have hlhs : Real.sqrt (∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0}, u H) ω‖ ^ 2) =
      ‖(WithLp.toLp 2 (∑ H : {H : LC.PIdx k // H ≠ 0}, u H) :
        EuclideanSpace ℂ (LowOmegaOut P k κ))‖ := by
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (∑ H : {H : LC.PIdx k // H ≠ 0}, u H)),
      Real.sqrt_sq (norm_nonneg _)]
  change Real.sqrt (∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0}, u H) ω‖ ^ 2) ≤ Real.sqrt R
  rw [hlhs, hsum_eq]
  calc ‖∑ H : {H : LC.PIdx k // H ≠ 0}, (WithLp.toLp 2 (u H) : EuclideanSpace ℂ (LowOmegaOut P k κ))‖
      ≤ ∑ H : {H : LC.PIdx k // H ≠ 0},
          ‖(WithLp.toLp 2 (u H) : EuclideanSpace ℂ (LowOmegaOut P k κ))‖ := norm_sum_le _ _
    _ ≤ ∑ _H : {H : LC.PIdx k // H ≠ 0}, (4 ^ k : ℝ)⁻¹ * Real.sqrt R :=
        Finset.sum_le_sum fun H _ => hterm H
    _ = (Fintype.card {H : LC.PIdx k // H ≠ 0} : ℝ) * ((4 ^ k : ℝ)⁻¹ * Real.sqrt R) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (4 ^ k : ℝ) * ((4 ^ k : ℝ)⁻¹ * Real.sqrt R) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : Fintype.card {H : LC.PIdx k // H ≠ 0} ≤ 4 ^ k :=
          (Fintype.card_subtype_le _).trans_eq (LC.card_pidx k)
        exact_mod_cast hc
    _ = Real.sqrt R := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)), one_mul]

/-- Low-range specialization of `norm_M_le`: `‖M w‖₂ ≤ √((32 / λ³) y)` for `θ = outTheta LP π`
and `‖ψ‖₂² ≤ 1`. -/
theorem norm_M_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S_sec : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k (TC.Dat k))
    (π : Bool) {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    (K : {H : LC.PIdx k // H ≠ 0} → CMatrix (Fin 2 × Fin D)) (hK : ∀ H, ‖K H‖ ≤ 1)
    (C : CMatrix (Fin 2 × Fin D)) (hC : C ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ)
    {ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 ≤ 1) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    let w := (LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
      (C ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ LC.final P VA VB ψ
    Real.sqrt (∑ ω, ‖(∑ H : {H : LC.PIdx k // H ≠ 0},
        LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
          (K H ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
          (LC.lift P (BH P k (TC.Dat k) π (outTheta LP π) cs.lam D₀ E₀ H.1) *ᵥ w)) ω‖ ^ 2) ≤
      Real.sqrt (32 / cs.lam ^ 3 * outLen LP π) := by
  refine (norm_M_le P S_sec hpA hηA hpB hηB hr ϕ π (outTheta_pos LP π) cs.lam_pos hD hE K hK
    C hC ψ).trans (Real.sqrt_le_sqrt ?_)
  have hθ : (1 + outTheta LP π) / outTheta LP π ≤ 2 / cs.lam * outLen LP π :=
    one_add_outTheta_div_le LP π
  have hlam : 2 * (1 + cs.lam) / cs.lam ≤ 4 / cs.lam :=
    div_le_div_of_nonneg_right (by linarith [cs.lam_le_one]) cs.lam_pos.le
  have hlam2 : (2 * (1 + cs.lam) / cs.lam) ^ 2 ≤ (4 / cs.lam) ^ 2 :=
    pow_le_pow_left₀ (by have := cs.lam_pos; positivity) hlam 2
  have hprod : (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2 ≤
      32 / cs.lam ^ 3 * outLen LP π := by
    calc (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2
        ≤ (2 / cs.lam * outLen LP π) * (4 / cs.lam) ^ 2 :=
          mul_le_mul hθ hlam2 (sq_nonneg _)
            (mul_nonneg (by have := cs.lam_pos; positivity) (outLen_pos LP π).le)
      _ = 32 / cs.lam ^ 3 * outLen LP π := by ring
  calc (1 + outTheta LP π) / outTheta LP π * (2 * (1 + cs.lam) / cs.lam) ^ 2 * ∑ x, ‖ψ x‖ ^ 2
      ≤ (32 / cs.lam ^ 3 * outLen LP π) * 1 :=
        mul_le_mul hprod hψ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by have := cs.lam_pos; positivity) (outLen_pos LP π).le)
    _ = 32 / cs.lam ^ 3 * outLen LP π := mul_one _

end MainBounds

end

end Indefinite.LApp
