import Indefinite.TCRegisterOps
import Indefinite.LAppLoewner

/-!
# Bell pairs with weights, part A: the transfer identity (`LAppTransferA`)

**Paper.** Appendix `app:weights` ("Discounting repeated inputs"), subsection `app:symbols`
("Bell pairs with weights"): in dimension `n` write `S = ∑_i Φ_{Y i}` and `K = (I + θS)⁻¹`; on a
new pair `Φ_{Y j}`, `K Φ_{Y j} K = R' Φ_{Y j} R'` with `R' = K^{T_Y}_{Y → j}`, and eq. `(transfer)`
`K^{T_Y} = (I + θ av_Y K)[I + θ(I + S^{T_Y})]⁻¹`.  The proof in the paper: in blocks on `Y`,
invariance gives `[X_{ij}, K_{ab}] = δ_{ja} K_{ib} - δ_{ib} K_{aj}`, hence
`(SK)^{T_Y} = K^{T_Y} S^{T_Y} + K^{T_Y} - av_Y K`; transpose `K + θSK = I`.  The weights `R_s`
of eq. `(weightsE)` are transferred weights of this kind.

**Plan.** Tier C outline 5.6 (row `LAppTransfer`: `[L14]`, FL8) and
lower-bound appendix outline §5.1 (`LAppTransfer`), `[L14]` steps (1)–(5) and (8).  The module
`LAppTransfer` is split at the positivity FL8: this file is the register algebra (it never uses
`I + S^{T_Y} ⪰ 0`); `LAppTransfer` imports it and proves FL8 (`one_add_pt_nonneg`, `[L14]` (6))
and the bounds `0 ⪯ K^{T_Y} ⪯ (1 + θ) I` (`transfer_bounds`, `[L14]` (7)).  Consumers
(`LAppPermSpan`, `LAppWeightsDef`) import `LAppTransfer` only.

## Conventions

* `ℛ : TC.Regs Ω L k` is a register layout (`TCRegisters`), `n = 2^k`, `N = 4^k`.  The center is
  a register `Y`, the partners a finset `P` with `Y ∉ P`.  Operators follow the zero convention
  of `TC.Regs.op1`/`op2` (`Φ_{Y j} = ℛ.bellAt Y j` vanishes where `Y` or `j` is absent), and
  `av_Y = ℛ.avAt Y`, `T_Y = ℛ.ptAt Y` follow the block convention of `TCRegisterOpsA` (identity
  on the `Y`-absent block, mixed blocks dropped).  All identities below hold globally on `Ω`
  with these conventions.
* `Ssum ℛ Y P = ∑_{j ∈ P} Φ_{Y j}` is the paper's `S`, `bellResolvent ℛ Y P θ = (1 + θS)⁻¹` is
  `K`, and `transferWeight ℛ Y P θ = K^{T_Y}`.  The strength `θ : ℝ` acts as `(θ : ℂ) •`.  The
  statements assume `0 ≤ θ`, so that `1 + θS ⪰ 1` is invertible (for `θ < 0` Mathlib's inverse
  of a singular matrix is `0` and the identities can fail).  The plan's `transfer_formula`
  assumed `0 < θ`; `θ = 0` is included here.
* **No relabelling map** (as in `TCRegisterOps`).  The paper's `R' = K^{T_Y}_{Y → j}` is the
  transferred weight built at its own center `j` with the same partners,
  `transferWeight ℛ j P θ = ℛ.ptAt j (1 + θ ∑_{i ∈ P} Φ_{j i})⁻¹` (relabelling `Y → j` commutes
  with the inverse).  So the plan's `bell_weight_transfer` reads
  `K_Y Φ_{Y j} K_Y = R'_j Φ_{Y j} R'_j` with `K_Y = bellResolvent ℛ Y P θ` and
  `R'_j = transferWeight ℛ j P θ` (`j ∉ P`, `j ≠ Y`).  For the weights `R_s` of eq. `(weightsE)`
  take the center `I_s` and the partners `{I_i : i < s}`; for `C_t^u` of LApp `[H7]` (6) the
  center `u_t` and the partners `{u_i : i < t}`.
* The generator `Ω_G = -(Gᵀ)_Y + ∑_{j ∈ P} G_j` of `[L14]` (1) is `symGen ℛ Y P G`.  The plan's
  entrywise `block_identity` is stated in operator form, for every `K` commuting with all `Ω_G`.

## Main statements

* `Ssum_commute_gen` (`[L14]` (1)) and `bellResolvent_commute_gen` (`[L14]` (2), E16); the
  locality facts `Ssum_commute_op1`, `bellResolvent_commute_op1`, `transferWeight_commute_op1`
  (operators on registers outside `{Y} ∪ P`);
* `block_identity` (`[L14]` (3)–(4)): `(SK)^{T_Y} = K^{T_Y} S^{T_Y} + K^{T_Y} - av_Y K`;
* `transferWeight_mul` and `transfer_formula` (`[L14]` (5), the identity of eq. `(transfer)`);
* `avAt_ptAt`, `avAt_bellResolvent_ge`, `avAt_transferWeight_ge` (`av_Y K ⪰ (1 - θ|P|/N) I`,
  LApp `[H7]` (9));
* `bellResolvent_mul_bellAt`, `bellAt_mul_bellResolvent`, `bell_weight_transfer` (`[L14]` (8)).

## Proof notes

* `Ssum_commute_gen`: `bell_transfer`, `bell_transfer_left` give `Φ_{Y j} (Gᵀ)_Y = Φ_{Y j} G_j`
  and `(Gᵀ)_Y Φ_{Y j} = G_j Φ_{Y j}`, so `Φ_{Y j}` kills `-(Gᵀ)_Y + G_j` on both sides; the other
  `G_i` commute with `Φ_{Y j}` (`op1_op2_commute`).
* `block_identity`, without entries: `Φ_{Y j} = n⁻¹ ∑_{a,b} (E_{ab})_Y (E_{ab})_j` (`bellProj`,
  `op1_mul_op1`), so `S = n⁻¹ ∑_{a,b} (E_{ab})_Y X_{ab}` with `X_{ab} = ∑_{j ∈ P} (E_{ab})_j`,
  which commutes with every `op1 Y`.  The hypothesis at `G = E_{ab}` gives
  `[X_{ab}, K] = [(E_{ba})_Y, K]`; applying `ptAt Y` (`ptAt_op1_mul`, `ptAt_mul_op1`,
  `ptAt_mul_left/right`) gives `[X_{ab}, K^{T_Y}] = K^{T_Y} (E_{ab})_Y - (E_{ab})_Y K^{T_Y}`.  Then
  `(SK)^{T_Y} - K^{T_Y} S^{T_Y} = n⁻¹ ∑_{a,b} [X_{ab}, K^{T_Y}] (E_{ba})_Y`, which is
  `K^{T_Y} - av_Y K^{T_Y}` by the defining formulas of `avAt`, `ptAt` (`TCRegisterOpsA`), and
  `av_Y K^{T_Y} = av_Y K` (`avAt_ptAt`).
* `transferWeight_mul`: `(1 + θS) K = 1` (`1 + θS` is positive definite: `Ssum_posSemidef`,
  `LC.posDef_one_add_smul`); apply `ptAt Y` (`ptAt_one`) and `block_identity` with
  `bellResolvent_commute_gen`.  `transfer_formula`: `1 + θ av_Y K ⪰ 1` is invertible
  (`avAt_bellResolvent_nonneg`), so by determinants the right factor of `transferWeight_mul`
  is invertible as well.
* `avAt_bellResolvent_ge`: `K ⪰ 1 - θS` (`LC.one_sub_le_inv`); `av_Y` is positive and unital,
  and `av_Y S = N⁻¹ ∑_{j ∈ P} P_Y P_j ⪯ (|P| / N) I` (`avAt_Ssum`, `op2_one`).
* `bellResolvent_mul_bellAt`, the swap route, with `W = SWAP_{Y j}` (`swapAt`), `P_a = op1 a 1`:
  (i) `W Φ_{Y j} = Φ_{Y j}`; (ii) `X Φ_{a b} = W X^{T_a} Φ_{a b}` for every `X` commuting with
  `P_a` and with every `op1 b A` (blockwise Bell transfer, `{a, b} = {Y, j}`);
  (iii) `W S_Y W = S_j P_Y P_j` (`swapAt_mul_op1`, `swapAt_mul_self`), hence
  `W K_Y W = K_j P_Y P_j`; (iv) (ii) at the center `j` for `X = R'_j` (`ptAt j` is an involution
  on operators commuting with `P_j`) gives `R'_j Φ_{Y j} = W K_j Φ_{Y j}`, and by (iii), (i)
  `K_j Φ_{Y j} = W K_Y Φ_{Y j}`; finally `W² = P_Y P_j` commutes with `K_Y`.
  `bellAt_mul_bellResolvent` is the adjoint statement.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open scoped Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

/-! ### The Bell sum, its symmetry generators, the resolvent and the transferred weight -/

/-- **The Bell sum** `S = ∑_{j ∈ P} Φ_{Y j}` of `app:symbols` (center `Y`, partners `P`; meant
for `Y ∉ P`). -/
def Ssum (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (P : Finset (TC.Addr L)) : Matrix Ω Ω ℂ :=
  ∑ j ∈ P, ℛ.bellAt Y j

/-- The symmetry generator `Ω_G = -(Gᵀ)_Y + ∑_{j ∈ P} G_j` of `[L14]` (1) (the derivative of
`Ū_Y ⊗ U^{⊗P}`), for `G ∈ M_n`. -/
def symGen (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (P : Finset (TC.Addr L))
    (G : Matrix (TC.Dat k) (TC.Dat k) ℂ) : Matrix Ω Ω ℂ :=
  -ℛ.op1 Y Gᵀ + ∑ j ∈ P, ℛ.op1 j G

/-- **The resolvent** `K = (1 + θS)⁻¹` with `S = Ssum ℛ Y P` (Mathlib's inverse; invertible for
`0 ≤ θ`, `bellResolvent_posDef`). -/
def bellResolvent (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ) :
    Matrix Ω Ω ℂ :=
  (1 + (θ : ℂ) • Ssum ℛ Y P)⁻¹

/-- **The transferred weight** `K^{T_Y}`, the partial transpose of the resolvent on its center.
At the center `j` it is the paper's `R' = K^{T_Y}_{Y → j}` (module docstring). -/
def transferWeight (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ) :
    Matrix Ω Ω ℂ :=
  ℛ.ptAt Y (bellResolvent ℛ Y P θ)

section Lemmas

variable (ℛ : TC.Regs Ω L k) {Y j : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}

theorem transferWeight_def (Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ) :
    transferWeight ℛ Y P θ = ℛ.ptAt Y (1 + (θ : ℂ) • Ssum ℛ Y P)⁻¹ :=
  rfl

/-! ### Elementary facts on `S` -/

omit [Fintype Ω] in
@[simp] theorem Ssum_empty : Ssum ℛ Y ∅ = 0 := by
  unfold Ssum
  exact Finset.sum_empty

omit [Fintype Ω] in
theorem Ssum_insert (hj : j ∉ P) : Ssum ℛ Y (insert j P) = ℛ.bellAt Y j + Ssum ℛ Y P := by
  unfold Ssum
  exact Finset.sum_insert hj

@[simp] theorem bellResolvent_empty : bellResolvent ℛ Y ∅ θ = 1 := by
  rw [bellResolvent, Ssum_empty, smul_zero, add_zero, inv_one]

@[simp] theorem transferWeight_empty : transferWeight ℛ Y ∅ θ = 1 := by
  rw [transferWeight, bellResolvent_empty, ℛ.ptAt_one]

/-- `Φ_{Y j}` is positive (a Hermitian projector). -/
theorem bellAt_posSemidef (hYj : Y ≠ j) : (ℛ.bellAt Y j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (ℛ.bellAt Y j)
  rwa [(ℛ.bellAt_isHermitian hYj).eq, ℛ.bellAt_mul_self hYj] at h

theorem Ssum_posSemidef (hY : Y ∉ P) : (Ssum ℛ Y P).PosSemidef := by
  unfold Ssum
  exact Matrix.posSemidef_sum P fun i hi => bellAt_posSemidef ℛ (ne_of_mem_of_not_mem hi hY).symm

/-- `S^{T_Y} = n⁻¹ ∑_{j ∈ P} SWAP_{Y j}` (LApp `[H7]` (8)). -/
theorem ptAt_Ssum (hY : Y ∉ P) :
    ℛ.ptAt Y (Ssum ℛ Y P) = (2 ^ k : ℂ)⁻¹ • ∑ i ∈ P, ℛ.swapAt Y i := by
  rw [Ssum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => ℛ.ptAt_bell (ne_of_mem_of_not_mem hi hY).symm

/-- `av_Y S = N⁻¹ ∑_{j ∈ P} P_Y P_j` (`op2_one`). -/
theorem avAt_Ssum (hY : Y ∉ P) :
    ℛ.avAt Y (Ssum ℛ Y P) = (4 ^ k : ℂ)⁻¹ • ∑ i ∈ P, ℛ.op2 Y i 1 := by
  rw [Ssum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => ℛ.avAt_bell (ne_of_mem_of_not_mem hi hY).symm

/-- `S` commutes with every operator on a register outside `{Y} ∪ P`. -/
theorem Ssum_commute_op1 (hY : Y ∉ P) (hjY : j ≠ Y) (hj : j ∉ P)
    (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (Ssum ℛ Y P) (ℛ.op1 j A) := by
  unfold Ssum
  exact Commute.sum_left _ _ _ fun i hi =>
    (ℛ.op1_op2_commute (ne_of_mem_of_not_mem hi hY).symm hjY (ne_of_mem_of_not_mem hi hj).symm A
      (LC.bellProj (TC.Dat k))).symm

/-- **`[L14]` (1)**: `S` commutes with every symmetry generator `Ω_G`. -/
theorem Ssum_commute_gen (hY : Y ∉ P) (G : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (Ssum ℛ Y P) (symGen ℛ Y P G) := by
  unfold Ssum
  refine Commute.sum_left _ _ _ fun i hi => ?_
  have hYi : Y ≠ i := (ne_of_mem_of_not_mem hi hY).symm
  have hsplit : symGen ℛ Y P G =
      (-ℛ.op1 Y Gᵀ + ℛ.op1 i G) + ∑ j ∈ P.erase i, ℛ.op1 j G := by
    rw [symGen, ← Finset.add_sum_erase P (fun j => ℛ.op1 j G) hi, add_assoc]
  rw [hsplit]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun j hj => ?_)
  · have hR : ℛ.bellAt Y i * (-ℛ.op1 Y Gᵀ + ℛ.op1 i G) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_neg, ℛ.bell_transfer hYi Gᵀ, Matrix.transpose_transpose,
        neg_add_cancel]
    have hL : (-ℛ.op1 Y Gᵀ + ℛ.op1 i G) * ℛ.bellAt Y i = 0 := by
      rw [Matrix.add_mul, Matrix.neg_mul, ℛ.bell_transfer_left hYi Gᵀ, Matrix.transpose_transpose,
        neg_add_cancel]
    exact hR.trans hL.symm
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjY : j ≠ Y := ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hj) hY
    exact (ℛ.op1_op2_commute hYi hjY hji G (LC.bellProj (TC.Dat k))).symm

/-! ### The resolvent -/

/-- **`[L14]` (2)**: `K = (1 + θS)⁻¹` commutes with every `Ω_G` (E16: `commute_nonsing_inv`). -/
theorem bellResolvent_commute_gen (hY : Y ∉ P) (θ : ℝ) (G : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (bellResolvent ℛ Y P θ) (symGen ℛ Y P G) :=
  (commute_nonsing_inv ((Commute.one_right _).add_right
    ((Ssum_commute_gen ℛ hY G).symm.smul_right (θ : ℂ)))).symm

/-- `K` commutes with every operator on a register outside `{Y} ∪ P`. -/
theorem bellResolvent_commute_op1 (hY : Y ∉ P) (hjY : j ≠ Y) (hj : j ∉ P) (θ : ℝ)
    (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) : Commute (bellResolvent ℛ Y P θ) (ℛ.op1 j A) :=
  (commute_nonsing_inv ((Commute.one_right _).add_right
    ((Ssum_commute_op1 ℛ hY hjY hj A).symm.smul_right (θ : ℂ)))).symm

/-- The transferred weight commutes with every operator on a register outside `{Y} ∪ P` (for
the weights of eq. `(weightsE)`: `R_s` commutes with the operators on `O_t`). -/
theorem transferWeight_commute_op1 (hY : Y ∉ P) (hjY : j ≠ Y) (hj : j ∉ P) (θ : ℝ)
    (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) : Commute (transferWeight ℛ Y P θ) (ℛ.op1 j A) := by
  have hM : ∀ B, Commute (ℛ.op1 j A) (ℛ.op1 Y B) := fun B => ℛ.op1_commute hjY A B
  show ℛ.ptAt Y (bellResolvent ℛ Y P θ) * ℛ.op1 j A =
    ℛ.op1 j A * ℛ.ptAt Y (bellResolvent ℛ Y P θ)
  rw [← ℛ.ptAt_mul_right hM, ← ℛ.ptAt_mul_left hM, (bellResolvent_commute_op1 ℛ hY hjY hj θ A).eq]

theorem bellResolvent_posDef (hθ : 0 ≤ θ) (hY : Y ∉ P) : (bellResolvent ℛ Y P θ).PosDef :=
  (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hY) hθ).inv

theorem bellResolvent_le_one (hθ : 0 ≤ θ) (hY : Y ∉ P) : bellResolvent ℛ Y P θ ≤ 1 := by
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤ 1 + (θ : ℂ) • Ssum ℛ Y P := by
    rw [Complex.ofReal_one, one_smul]
    exact le_add_of_nonneg_right
      ((Ssum_posSemidef ℛ hY).smul (Complex.zero_le_real.mpr hθ)).nonneg
  have h := LC.inv_le_of_scalar_le one_pos h1
  rwa [inv_one, Complex.ofReal_one, one_smul] at h

theorem avAt_bellResolvent_nonneg (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    0 ≤ ℛ.avAt Y (bellResolvent ℛ Y P θ) :=
  Matrix.nonneg_iff_posSemidef.mpr
    (ℛ.avAt_posSemidef Y (bellResolvent_posDef ℛ hθ hY).posSemidef)

theorem avAt_bellResolvent_le_one (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    ℛ.avAt Y (bellResolvent ℛ Y P θ) ≤ 1 := by
  rw [Matrix.le_iff, ← ℛ.avAt_one Y, ← map_sub]
  exact ℛ.avAt_posSemidef Y (Matrix.le_iff.mp (bellResolvent_le_one ℛ hθ hY))

/-! ### Private helpers for the block identity and Bell transfer -/

private theorem bellProj_eq_sum_single (k : ℕ) :
    LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
      ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single a b (1 : ℂ) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply,
    smul_eq_mul]
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
  by_cases hx : x1 = x2
  · by_cases hy : y1 = y2
    · subst hx; subst hy
      rw [if_pos ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single y1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ y1) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ x1) h
    · rw [if_neg fun h => hy h.2]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · have h2 : ¬(a = x2 ∧ b = y2) := fun hh => hy (h1.2.symm.trans hh.2)
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  · rw [if_neg fun h => hx h.1]
    have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        by_cases h1 : a = x1 ∧ b = y1
        · have h2 : ¬(a = x2 ∧ b = y2) := fun hh => hx (h1.1.symm.trans hh.1)
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [hz, mul_zero]

private theorem swapMatrix_eq_sum_single (k : ℕ) :
    LC.swapMatrix (TC.Dat k) =
      ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single b a (1 : ℂ) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [LC.swapMatrix_apply]
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
  by_cases h1 : x1 = y2 ∧ x2 = y1
  · rw [if_pos h1, Finset.sum_eq_single x1]
    · rw [Finset.sum_eq_single x2]
      · simp [h1.1, h1.2]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ x2) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro h; exact absurd (Finset.mem_univ x1) h
  · rw [if_neg h1]
    exact (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      by_cases ha : a = x1 ∧ b = y1
      · have hb : ¬(b = x2 ∧ a = y2) := fun hh => h1 ⟨ha.1.symm.trans hh.2, hh.1.symm.trans ha.2⟩
        rw [if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]).symm

private theorem swapMatrix_mul_bellProj (k : ℕ) :
    LC.swapMatrix (TC.Dat k) * LC.bellProj (TC.Dat k) = LC.bellProj (TC.Dat k) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, LC.bellProj_apply]
  simp only [LC.swapMatrix_apply, LC.bellProj_apply]
  rw [Finset.sum_eq_single x2]
  · rw [Finset.sum_eq_single x1]
    · simp only [and_self, if_true, one_mul]
      exact if_congr ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩ rfl rfl
    · intro z2 _ hz2
      rw [if_neg fun h => hz2 h.1.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ x1) h
  · intro z1 _ hz1
    exact Finset.sum_eq_zero fun z2 _ => by
      rw [if_neg fun h => hz1 h.2.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x2) h

private theorem bellAt_eq_sum_single (hYj : Y ≠ j) :
    ℛ.bellAt Y j = (2 ^ k : ℂ)⁻¹ •
      ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 j (Matrix.single a b 1) := by
  rw [TC.Regs.bellAt, bellProj_eq_sum_single, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ℛ.op2_sum]
  exact Finset.sum_congr rfl fun b _ => (ℛ.op1_mul_op1 hYj _ _).symm

private theorem avAt_ptAt_aux (a : TC.Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.avAt a (ℛ.ptAt a X) = ℛ.avAt a X := by
  ext ω ω'
  cases hω : (ℛ.lens a).get ω with
  | none =>
    rw [ℛ.avAt_apply_of_get_eq_none_left hω, ℛ.avAt_apply_of_get_eq_none_left hω,
      ℛ.ptAt_apply_of_get_eq_none_left hω]
    by_cases hω' : (ℛ.lens a).get ω' = none <;> simp [hω']
  | some u =>
    cases hω' : (ℛ.lens a).get ω' with
    | none =>
      rw [ℛ.avAt_apply_of_get_eq_none_right hω', ℛ.avAt_apply_of_get_eq_none_right hω',
        ℛ.ptAt_apply_of_get_eq_none_right hω']
      simp [hω]
    | some u' =>
      rw [ℛ.avAt_apply_of_get hω hω', ℛ.avAt_apply_of_get hω hω']
      by_cases hu : u = u'
      · rw [if_pos hu, if_pos hu]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : (ℛ.lens a).get ((ℛ.lens a).set ω v) = some v := by
          rw [(ℛ.lawful a).get_set, hω, Option.map_some]
        have h2 : (ℛ.lens a).get ((ℛ.lens a).set ω' v) = some v := by
          rw [(ℛ.lawful a).get_set, hω', Option.map_some]
        rw [ℛ.ptAt_apply_of_get h1 h2, (ℛ.lawful a).set_set, (ℛ.lawful a).set_set]
      · rw [if_neg hu, if_neg hu]

private theorem ptAt_mul_Q_eq_Q_mul_ptAt_mul_Q (a : TC.Addr L) (X : Matrix Ω Ω ℂ) :
    ℛ.ptAt a X * (1 - ℛ.op1 a 1) = (1 - ℛ.op1 a 1) * ℛ.ptAt a X * (1 - ℛ.op1 a 1) := by
  have hPQ : ∀ M : Matrix (TC.Dat k) (TC.Dat k) ℂ, ℛ.op1 a M * (1 - ℛ.op1 a 1) = 0 := fun M => by
    rw [Matrix.mul_sub, Matrix.mul_one, ← ℛ.op1_mul, Matrix.mul_one, sub_self]
  have hQP : ∀ M : Matrix (TC.Dat k) (TC.Dat k) ℂ, (1 - ℛ.op1 a 1) * ℛ.op1 a M = 0 := fun M => by
    rw [Matrix.sub_mul, Matrix.one_mul, ← ℛ.op1_mul, Matrix.one_mul, sub_self]
  have hQQ : (1 - ℛ.op1 a 1) * (1 - ℛ.op1 a 1) = (1 - ℛ.op1 a 1 : Matrix Ω Ω ℂ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPQ 1, sub_zero]
  have h1 : ℛ.ptAt a X * (1 - ℛ.op1 a 1) = (1 - ℛ.op1 a 1) * X * (1 - ℛ.op1 a 1) := by
    rw [ℛ.ptAt_apply, Matrix.add_mul, Matrix.sum_mul]
    have hs : ∑ v : TC.Dat k, (∑ w : TC.Dat k,
        ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) * (1 - ℛ.op1 a 1) =
        0 := Finset.sum_eq_zero fun v _ => by
      rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun w _ => by rw [Matrix.mul_assoc, hPQ, Matrix.mul_zero]
    rw [hs, zero_add, Matrix.mul_assoc, hQQ]
  rw [h1, ℛ.ptAt_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hs : ∑ v : TC.Dat k, (1 - ℛ.op1 a 1) * (∑ w : TC.Dat k,
      ℛ.op1 a (Matrix.single v w 1) * X * ℛ.op1 a (Matrix.single v w 1)) * (1 - ℛ.op1 a 1) =
      0 := Finset.sum_eq_zero fun v _ => by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun w _ => by
      rw [← Matrix.mul_assoc (1 - ℛ.op1 a 1), ← Matrix.mul_assoc (1 - ℛ.op1 a 1), hQP,
        Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hs, zero_add, ← Matrix.mul_assoc (1 - ℛ.op1 a 1), ← Matrix.mul_assoc (1 - ℛ.op1 a 1), hQQ,
    Matrix.mul_assoc ((1 - ℛ.op1 a 1) * X), hQQ]

private theorem swapAt_mul_bellAt (hYj : Y ≠ j) :
    ℛ.swapAt Y j * ℛ.bellAt Y j = ℛ.bellAt Y j := by
  rw [TC.Regs.swapAt, TC.Regs.bellAt, ← ℛ.op2_mul hYj, swapMatrix_mul_bellProj]

private theorem ptAt_mul_bellAt (hYj : Y ≠ j) (X : Matrix Ω Ω ℂ)
    (hX : ∀ A : Matrix (TC.Dat k) (TC.Dat k) ℂ, Commute X (ℛ.op1 j A)) :
    ℛ.ptAt Y X * ℛ.bellAt Y j = ℛ.swapAt Y j * X * ℛ.bellAt Y j := by
  have hQ : (1 - ℛ.op1 Y 1) * ℛ.bellAt Y j = 0 := by
    rw [TC.Regs.bellAt, Matrix.sub_mul, Matrix.one_mul, ℛ.op1_mul_op2_left hYj,
      Matrix.one_kronecker_one, Matrix.one_mul, sub_self]
  have hW : ∑ v : TC.Dat k, ∑ w : TC.Dat k,
      ℛ.op1 Y (Matrix.single v w 1) * ℛ.op1 j (Matrix.single w v 1) = ℛ.swapAt Y j := by
    rw [TC.Regs.swapAt, swapMatrix_eq_sum_single, ℛ.op2_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ℛ.op2_sum]
    exact Finset.sum_congr rfl fun w _ => ℛ.op1_mul_op1 hYj _ _
  rw [ℛ.ptAt_apply, Matrix.add_mul, Matrix.mul_assoc ((1 - ℛ.op1 Y 1) * X), hQ, Matrix.mul_zero,
    add_zero, Matrix.sum_mul, ← hW, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have htr : ℛ.op1 Y (Matrix.single v w (1 : ℂ)) * ℛ.bellAt Y j =
      ℛ.op1 j (Matrix.single w v (1 : ℂ)) * ℛ.bellAt Y j := by
    rw [ℛ.bell_transfer_left hYj, Matrix.transpose_single]
  calc ℛ.op1 Y (Matrix.single v w 1) * X * ℛ.op1 Y (Matrix.single v w 1) * ℛ.bellAt Y j
      = ℛ.op1 Y (Matrix.single v w 1) * X * (ℛ.op1 Y (Matrix.single v w 1) * ℛ.bellAt Y j) := by
        simp only [Matrix.mul_assoc]
    _ = ℛ.op1 Y (Matrix.single v w 1) * (X * ℛ.op1 j (Matrix.single w v 1)) * ℛ.bellAt Y j := by
        rw [htr]; simp only [Matrix.mul_assoc]
    _ = ℛ.op1 Y (Matrix.single v w 1) * ℛ.op1 j (Matrix.single w v 1) * X * ℛ.bellAt Y j := by
        rw [(hX _).eq]; simp only [Matrix.mul_assoc]

private theorem swapAt_mul_Ssum (hY : Y ∉ P) (hj : j ∉ P) (hYj : Y ≠ j) :
    ℛ.swapAt j Y * Ssum ℛ j P = Ssum ℛ Y P * ℛ.swapAt j Y := by
  unfold Ssum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hji : j ≠ i := (ne_of_mem_of_not_mem hi hj).symm
  have hYi : Y ≠ i := (ne_of_mem_of_not_mem hi hY).symm
  rw [bellAt_eq_sum_single ℛ hji, bellAt_eq_sum_single ℛ hYi, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcomm : Commute (ℛ.swapAt j Y) (ℛ.op1 i (Matrix.single a b 1)) :=
    (ℛ.op1_op2_commute hYj.symm hji.symm hYi.symm (Matrix.single a b 1)
      (LC.swapMatrix (TC.Dat k))).symm
  calc ℛ.swapAt j Y * (ℛ.op1 j (Matrix.single a b 1) * ℛ.op1 i (Matrix.single a b 1))
      = (ℛ.swapAt j Y * ℛ.op1 j (Matrix.single a b 1)) * ℛ.op1 i (Matrix.single a b 1) := by
        simp only [Matrix.mul_assoc]
    _ = ℛ.op1 Y (Matrix.single a b 1) * (ℛ.swapAt j Y * ℛ.op1 i (Matrix.single a b 1)) := by
        rw [ℛ.swapAt_mul_op1 hYj.symm]; simp only [Matrix.mul_assoc]
    _ = ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 i (Matrix.single a b 1) * ℛ.swapAt j Y := by
        rw [hcomm.eq]; simp only [Matrix.mul_assoc]

/-! ### The block identity and the transfer formula -/

/-- **The block identity** (`[L14]` (3)–(4), the plan's `block_identity` in operator form): for
every `K` commuting with all symmetry generators `Ω_G`,
`(SK)^{T_Y} = K^{T_Y} S^{T_Y} + K^{T_Y} - av_Y K`. -/
theorem block_identity (hY : Y ∉ P) {K : Matrix Ω Ω ℂ}
    (hK : ∀ G : Matrix (TC.Dat k) (TC.Dat k) ℂ, Commute K (symGen ℛ Y P G)) :
    ℛ.ptAt Y (Ssum ℛ Y P * K) =
      ℛ.ptAt Y K * ℛ.ptAt Y (Ssum ℛ Y P) + ℛ.ptAt Y K - ℛ.avAt Y K := by
  let X : TC.Dat k → TC.Dat k → Matrix Ω Ω ℂ :=
    fun a b => ∑ j ∈ P, ℛ.op1 j (Matrix.single a b 1)
  have hXcomm : ∀ (a b : TC.Dat k) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ),
      Commute (X a b) (ℛ.op1 Y M) := fun a b M =>
    Commute.sum_left _ _ _ fun j hj =>
      ℛ.op1_commute (ne_of_mem_of_not_mem hj hY) _ _
  have hS : Ssum ℛ Y P = (2 ^ k : ℂ)⁻¹ •
      ∑ a : TC.Dat k, ∑ b : TC.Dat k, ℛ.op1 Y (Matrix.single a b 1) * X a b := by
    unfold Ssum
    calc ∑ j ∈ P, ℛ.bellAt Y j
        = ∑ j ∈ P, (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 j (Matrix.single a b 1) :=
          Finset.sum_congr rfl fun j hj => bellAt_eq_sum_single ℛ (ne_of_mem_of_not_mem hj hY).symm
      _ = (2 ^ k : ℂ)⁻¹ • ∑ j ∈ P, ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 j (Matrix.single a b 1) :=
          (Finset.smul_sum).symm
      _ = (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            ∑ j ∈ P, ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 j (Matrix.single a b 1) := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            ℛ.op1 Y (Matrix.single a b 1) * X a b := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← Matrix.mul_sum]
  have hptS : ℛ.ptAt Y (Ssum ℛ Y P) = (2 ^ k : ℂ)⁻¹ •
      ∑ a : TC.Dat k, ∑ b : TC.Dat k, X a b * ℛ.op1 Y (Matrix.single b a 1) := by
    rw [hS, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ℛ.ptAt_mul_right (hXcomm a b), ℛ.ptAt_op1, Matrix.transpose_single, (hXcomm a b _).eq]
  have hptSK : ℛ.ptAt Y (Ssum ℛ Y P * K) = (2 ^ k : ℂ)⁻¹ •
      ∑ a : TC.Dat k, ∑ b : TC.Dat k, X a b * ℛ.ptAt Y K * ℛ.op1 Y (Matrix.single b a 1) := by
    rw [hS, Matrix.smul_mul, map_smul, Matrix.sum_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_assoc, ℛ.ptAt_op1_mul, Matrix.transpose_single, ℛ.ptAt_mul_left (hXcomm a b)]
  have hcomm_pt : ∀ a b : TC.Dat k,
      X a b * ℛ.ptAt Y K - ℛ.ptAt Y K * X a b =
        ℛ.ptAt Y K * ℛ.op1 Y (Matrix.single a b 1) -
          ℛ.op1 Y (Matrix.single a b 1) * ℛ.ptAt Y K := by
    intro a b
    have hc : K * (-ℛ.op1 Y (Matrix.single b a 1) + X a b) =
        (-ℛ.op1 Y (Matrix.single b a 1) + X a b) * K := by
      have h := (hK (Matrix.single a b 1)).eq
      rw [symGen, Matrix.transpose_single] at h
      exact h
    rw [Matrix.mul_add, Matrix.mul_neg, Matrix.add_mul, Matrix.neg_mul] at hc
    have hsub : X a b * K - K * X a b =
        ℛ.op1 Y (Matrix.single b a 1) * K - K * ℛ.op1 Y (Matrix.single b a 1) := by
      have h1 : -(ℛ.op1 Y (Matrix.single b a 1) * K) + X a b * K =
          -(K * ℛ.op1 Y (Matrix.single b a 1)) + K * X a b := hc.symm
      rw [← sub_eq_zero] at h1 ⊢
      rw [← h1]
      abel
    have hpt := congrArg (ℛ.ptAt Y) hsub
    rw [map_sub, map_sub, ℛ.ptAt_mul_left (hXcomm a b), ℛ.ptAt_mul_right (hXcomm a b),
      ℛ.ptAt_op1_mul, ℛ.ptAt_mul_op1, Matrix.transpose_single] at hpt
    exact hpt
  have hdiff : ℛ.ptAt Y (Ssum ℛ Y P * K) - ℛ.ptAt Y K * ℛ.ptAt Y (Ssum ℛ Y P) =
      (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        (ℛ.ptAt Y K * (ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 Y (Matrix.single b a 1)) -
          ℛ.op1 Y (Matrix.single a b 1) * ℛ.ptAt Y K * ℛ.op1 Y (Matrix.single b a 1)) := by
    rw [hptSK, hptS, Matrix.mul_smul, ← smul_sub, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Matrix.mul_assoc (ℛ.ptAt Y K) (X a b), ← Matrix.sub_mul, hcomm_pt a b, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hterm1 : (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
      ℛ.ptAt Y K * (ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 Y (Matrix.single b a 1)) =
      ℛ.ptAt Y K * ℛ.op1 Y 1 := by
    have hsum : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
        ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 Y (Matrix.single b a 1) =
        (2 ^ k : ℂ) • ℛ.op1 Y 1 := by
      have hinner : ∀ a : TC.Dat k,
          ∑ b : TC.Dat k, ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 Y (Matrix.single b a 1) =
            (2 ^ k : ℂ) • ℛ.op1 Y (Matrix.single a a 1) := by
        intro a
        have heq : ∀ b : TC.Dat k,
            ℛ.op1 Y (Matrix.single a b 1) * ℛ.op1 Y (Matrix.single b a 1) =
              ℛ.op1 Y (Matrix.single a a 1) := fun b => by
          rw [← ℛ.op1_mul, Matrix.single_mul_single_same, mul_one]
        simp only [heq, Finset.sum_const, Finset.card_univ, TC.card_dat,
          ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
      simp only [hinner, ← Finset.smul_sum, ← ℛ.op1_sum, Matrix.sum_single_one]
    simp_rw [← Matrix.mul_sum]
    rw [hsum, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  have hterm2 : (2 ^ k : ℂ)⁻¹ • ∑ a : TC.Dat k, ∑ b : TC.Dat k,
      ℛ.op1 Y (Matrix.single a b 1) * ℛ.ptAt Y K * ℛ.op1 Y (Matrix.single b a 1) =
      ℛ.avAt Y K - ℛ.ptAt Y K * (1 - ℛ.op1 Y 1) := by
    rw [← avAt_ptAt_aux ℛ Y K, ℛ.avAt_apply, ptAt_mul_Q_eq_Q_mul_ptAt_mul_Q ℛ Y K,
      add_sub_cancel_right]
  have hfinal : ℛ.ptAt Y (Ssum ℛ Y P * K) - ℛ.ptAt Y K * ℛ.ptAt Y (Ssum ℛ Y P) =
      ℛ.ptAt Y K - ℛ.avAt Y K := by
    rw [hdiff]
    simp only [Finset.sum_sub_distrib, smul_sub, hterm1, hterm2]
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [sub_eq_iff_eq_add.mp hfinal]
  abel

/-- The partially transposed resolvent equation (`[L14]` (5)):
`K^{T_Y} [1 + θ(1 + S^{T_Y})] = 1 + θ av_Y K`. -/
theorem transferWeight_mul (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    transferWeight ℛ Y P θ * (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P))) =
      1 + (θ : ℂ) • ℛ.avAt Y (bellResolvent ℛ Y P θ) := by
  have hdet : IsUnit (1 + (θ : ℂ) • Ssum ℛ Y P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hY) hθ).isUnit
  have hmul : (1 + (θ : ℂ) • Ssum ℛ Y P) * bellResolvent ℛ Y P θ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hmul
  have hpt := congrArg (ℛ.ptAt Y) hmul
  rw [map_add, map_smul, ℛ.ptAt_one,
    block_identity ℛ hY (bellResolvent_commute_gen ℛ hY θ)] at hpt
  rw [transferWeight, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_one]
  simp only [smul_add, smul_sub] at hpt ⊢
  rw [← hpt]
  abel

/-- **The transfer formula**, the identity of eq. `(transfer)` (`[L14]` (5)):
`K^{T_Y} = (1 + θ av_Y K) [1 + θ(1 + S^{T_Y})]⁻¹`. -/
theorem transfer_formula (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    transferWeight ℛ Y P θ =
      (1 + (θ : ℂ) • ℛ.avAt Y (bellResolvent ℛ Y P θ)) *
        (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P)))⁻¹ := by
  have hM : IsUnit (1 + (θ : ℂ) • ℛ.avAt Y (bellResolvent ℛ Y P θ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul
        (Matrix.nonneg_iff_posSemidef.mp (avAt_bellResolvent_nonneg ℛ hθ hY)) hθ).isUnit
  have hmul := transferWeight_mul ℛ hθ hY
  have hD : IsUnit (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P))).det := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_right (hd ▸ hM)
  calc transferWeight ℛ Y P θ
      = transferWeight ℛ Y P θ *
          ((1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P))) *
            (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P)))⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hD, Matrix.mul_one]
    _ = (1 + (θ : ℂ) • ℛ.avAt Y (bellResolvent ℛ Y P θ)) *
          (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P)))⁻¹ := by
        rw [← Matrix.mul_assoc, hmul]

/-! ### Averages over the center -/

/-- The normalized partial trace does not see the partial transpose: `av_a (X^{T_a}) = av_a X`
(also with the block conventions). -/
theorem avAt_ptAt (a : TC.Addr L) (X : Matrix Ω Ω ℂ) : ℛ.avAt a (ℛ.ptAt a X) = ℛ.avAt a X :=
  avAt_ptAt_aux ℛ a X

theorem avAt_transferWeight (Y : TC.Addr L) (P : Finset (TC.Addr L)) (θ : ℝ) :
    ℛ.avAt Y (transferWeight ℛ Y P θ) = ℛ.avAt Y (bellResolvent ℛ Y P θ) :=
  avAt_ptAt ℛ Y _

/-- **The average of the resolvent over its center** (LApp `[H7]` (9)):
`av_Y K ⪰ (1 - θ|P|/N) I`. -/
theorem avAt_bellResolvent_ge (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    ((1 - θ * P.card / 4 ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤
      ℛ.avAt Y (bellResolvent ℛ Y P θ) := by
  have h1 : 1 - (θ : ℂ) • Ssum ℛ Y P ≤ bellResolvent ℛ Y P θ :=
    LC.one_sub_le_inv (Ssum_posSemidef ℛ hY) hθ
  have h2 : 1 - (θ : ℂ) • ℛ.avAt Y (Ssum ℛ Y P) ≤ ℛ.avAt Y (bellResolvent ℛ Y P θ) := by
    rw [Matrix.le_iff]
    have hpsd := ℛ.avAt_posSemidef Y (Matrix.le_iff.mp h1)
    rwa [map_sub, map_sub, map_smul, ℛ.avAt_one] at hpsd
  have hS : ℛ.avAt Y (Ssum ℛ Y P) ≤ ((P.card / 4 ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    rw [avAt_Ssum ℛ hY]
    have hsum : ∑ i ∈ P, ℛ.op2 Y i 1 ≤ (P.card : ℂ) • (1 : Matrix Ω Ω ℂ) := by
      calc ∑ i ∈ P, ℛ.op2 Y i 1
          ≤ ∑ _i ∈ P, (1 : Matrix Ω Ω ℂ) :=
            Finset.sum_le_sum fun i hi => by
              have hYi : Y ≠ i := (ne_of_mem_of_not_mem hi hY).symm
              exact TC.isProj_le_one (ℛ.op2_isHermitian hYi Matrix.isHermitian_one)
                (by rw [← ℛ.op2_mul hYi, Matrix.one_mul])
        _ = (P.card : ℂ) • 1 := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have hc : (0 : ℂ) ≤ (4 ^ k : ℂ)⁻¹ := by
      have heq : (4 ^ k : ℂ)⁻¹ = (((4 ^ k : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [heq]
      exact Complex.zero_le_real.mpr (by positivity)
    have h := (Matrix.le_iff.mp hsum).smul hc
    rw [smul_sub, smul_smul] at h
    rw [Matrix.le_iff]
    convert h using 2
    push_cast
    rw [div_eq_inv_mul]
  have h3 : (θ : ℂ) • ℛ.avAt Y (Ssum ℛ Y P) ≤
      ((θ * P.card / 4 ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    have h := (Matrix.le_iff.mp hS).smul (Complex.zero_le_real.mpr hθ)
    rw [smul_sub, smul_smul] at h
    rw [Matrix.le_iff]
    convert h using 2
    push_cast
    ring
  calc ((1 - θ * P.card / 4 ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ)
      = 1 - ((θ * P.card / 4 ^ k : ℝ) : ℂ) • 1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    _ ≤ 1 - (θ : ℂ) • ℛ.avAt Y (Ssum ℛ Y P) := sub_le_sub_left h3 1
    _ ≤ ℛ.avAt Y (bellResolvent ℛ Y P θ) := h2

/-- The same for the transferred weight: `av_Y K^{T_Y} = av_Y K ⪰ (1 - θ|P|/N) I` (for
`C_t^u`: `av_{u_t} C_t^u ⪰ (1 - θ(t-1)/N) I`, LApp `[H7]` (9)). -/
theorem avAt_transferWeight_ge (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    ((1 - θ * P.card / 4 ^ k : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤
      ℛ.avAt Y (transferWeight ℛ Y P θ) := by
  rw [avAt_transferWeight]
  exact avAt_bellResolvent_ge ℛ hθ hY

/-! ### Bell pairs with weights (`[L14]` (8)) -/

/-- **Bell transfer of the weight**, right side: `K_Y Φ_{Y j} = R'_j Φ_{Y j}` with
`K_Y = (1 + θ ∑_{i ∈ P} Φ_{Y i})⁻¹` and `R'_j = (1 + θ ∑_{i ∈ P} Φ_{j i})⁻¹^{T_j}`. -/
theorem bellResolvent_mul_bellAt (hθ : 0 ≤ θ) (hY : Y ∉ P) (hj : j ∉ P) (hYj : Y ≠ j) :
    bellResolvent ℛ Y P θ * ℛ.bellAt Y j = transferWeight ℛ j P θ * ℛ.bellAt Y j := by
  have hYdet : IsUnit (1 + (θ : ℂ) • Ssum ℛ Y P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hY) hθ).isUnit
  have hjdet : IsUnit (1 + (θ : ℂ) • Ssum ℛ j P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hj) hθ).isUnit
  have hW : bellResolvent ℛ Y P θ * ℛ.swapAt j Y = ℛ.swapAt j Y * bellResolvent ℛ j P θ := by
    have hmul : ℛ.swapAt j Y * (1 + (θ : ℂ) • Ssum ℛ j P) =
        (1 + (θ : ℂ) • Ssum ℛ Y P) * ℛ.swapAt j Y := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul, swapAt_mul_Ssum ℛ hY hj hYj]
    calc bellResolvent ℛ Y P θ * ℛ.swapAt j Y
        = bellResolvent ℛ Y P θ *
            (ℛ.swapAt j Y * (1 + (θ : ℂ) • Ssum ℛ j P)) * bellResolvent ℛ j P θ := by
          simp only [Matrix.mul_assoc, bellResolvent, Matrix.mul_nonsing_inv _ hjdet,
            Matrix.mul_one]
      _ = bellResolvent ℛ Y P θ *
            ((1 + (θ : ℂ) • Ssum ℛ Y P) * ℛ.swapAt j Y) * bellResolvent ℛ j P θ := by
          rw [hmul]
      _ = ℛ.swapAt j Y * bellResolvent ℛ j P θ := by
          simp only [← Matrix.mul_assoc, bellResolvent, Matrix.nonsing_inv_mul _ hYdet,
            Matrix.one_mul]
  calc bellResolvent ℛ Y P θ * ℛ.bellAt Y j
      = bellResolvent ℛ Y P θ * (ℛ.swapAt j Y * ℛ.bellAt j Y) := by
        rw [swapAt_mul_bellAt ℛ hYj.symm, ℛ.bellAt_comm hYj]
    _ = ℛ.swapAt j Y * bellResolvent ℛ j P θ * ℛ.bellAt j Y := by
        rw [← Matrix.mul_assoc, hW]
    _ = transferWeight ℛ j P θ * ℛ.bellAt j Y :=
        (ptAt_mul_bellAt ℛ hYj.symm (bellResolvent ℛ j P θ)
          (bellResolvent_commute_op1 ℛ hj hYj hY θ)).symm
    _ = transferWeight ℛ j P θ * ℛ.bellAt Y j := by
        rw [ℛ.bellAt_comm hYj]

/-- Bell transfer of the weight, left side: `Φ_{Y j} K_Y = Φ_{Y j} R'_j`. -/
theorem bellAt_mul_bellResolvent (hθ : 0 ≤ θ) (hY : Y ∉ P) (hj : j ∉ P) (hYj : Y ≠ j) :
    ℛ.bellAt Y j * bellResolvent ℛ Y P θ = ℛ.bellAt Y j * transferWeight ℛ j P θ := by
  have h := congrArg Matrix.conjTranspose (bellResolvent_mul_bellAt ℛ hθ hY hj hYj)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (ℛ.bellAt_isHermitian hYj).eq,
    (bellResolvent_posDef ℛ hθ hY).isHermitian.eq, transferWeight, ← ℛ.ptAt_conjTranspose,
    (bellResolvent_posDef ℛ hθ hj).isHermitian.eq] at h
  exact h

/-- **Bell pairs with weights** (`app:symbols`, the plan's `bell_weight_transfer`):
`K Φ_{Y j} K = R' Φ_{Y j} R'` with `R' = K^{T_Y}_{Y → j} = transferWeight ℛ j P θ`. -/
theorem bell_weight_transfer (hθ : 0 ≤ θ) (hY : Y ∉ P) (hj : j ∉ P) (hYj : Y ≠ j) :
    bellResolvent ℛ Y P θ * ℛ.bellAt Y j * bellResolvent ℛ Y P θ =
      transferWeight ℛ j P θ * ℛ.bellAt Y j * transferWeight ℛ j P θ := by
  rw [bellResolvent_mul_bellAt ℛ hθ hY hj hYj, mul_assoc,
    bellAt_mul_bellResolvent ℛ hθ hY hj hYj, ← mul_assoc]

end Lemmas

end

end Indefinite.LApp
