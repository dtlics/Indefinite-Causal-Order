import Indefinite.LCOrdersA

/-!
# Regime-2 order transfer and centered `U`-test (`LCOrders`, C43, C45, C48)

Re-exports `Indefinite.LCOrdersA` (C43 / `[H31]`: `M_second_eq`, Hermiticity and `Σ`-commutation
of `M_first`/`M_second`, and `transfer_orders*`) and proves C45 (`U`-variation `BackwardData`,
`CenteredTestInstance`, and `a_second_bound`) together with the C48 / `[H33]` combining bound
`eq_rotation_of_a_first`.  Consumers (`TCRegimeHigh`) import this file only.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`):
* eq. `(transfer-orders)` (in `LCOrdersA`): `a_first = (1 - p) a_second + O(b^{3/2} √ε)`;
* the paragraph after the cancellation table (C45): expand `J_s(F)` in `M_second` using
  eq. `(calibration)` and group by `t`; each coefficient `B^U_{H t}` depends only on earlier
  samples, the environment through `t`, and `R`; later sampling operations cancel against their
  adjoints; the sign `y_t` is fair even after specifying both environment registers at `t` and
  tracing out the return, so `B^U_{H t}` is centered and independent of `U`; eq. `(backward)`
  and Lemma `lem:adaptive` bound `|a_second|`;
* eq. `(rotation)` (C48): combining eq. `(backward)` on `a_second` with eq. `(transfer-orders)`
  and the formula for `a_first` gives `|Re E T| ≲ b^{3/2} √ε`.
Appendix F (`sections/unequal.tex`, "When the longer list supports sampling"): the same bounds
with two-list norm scale `C · b √β` (master plan 3.3, 5.3).

**Plan.**  Tier C outline Part 5.3 row `LCOrders` (imports `TCInterfaces`, `LCAlignment`;
LC C43, C45, `[H31]`, `[H33]`; two-list norms `C · b √β`), Part 5.1 row `TCRegimeHigh`
(`regime_high`, `regime2_instance`).  Source: lower-bound outline C43, C45, C48 (1.G, 2.D),
FL-10, FL-23, §5.4 entry `LCOrders` (`M_second_eq`, `transfer_orders`, `U_backward_data`,
`a_second_bound`); lower-bound appendix outline `[H31]`, `[H33]`, FL20, FL29.

## Contents

* Re-exported from `LCOrdersA`: `M_second_eq`, `M_first_mul_alignSecond`, `Mfirst_isHermitian`,
  `Msecond_isHermitian`, `parityZ_comm_Mfirst`, `parityZ_comm_Msecond`, `transfer_orders_L2`,
  `transfer_orders`, `transfer_orders_le`, `transfer_orders_twoList`.
* `U`-variation derivative properties: `continuous_dVA_u`, `dVA_u_centered` (C13(ii) at `A`-slots).
* `B^U_{H t}` properties (C13(i)): `BU_isHermitian`, `BU_suppLE`, `BU_indepH'`, `BU_centered`.
* **`U_backward_data`** (complete `LC.BackwardData` for order `second`, `fam2` at `τ = 0`,
  flow `uFlow2`, coefficients `W.BU`) and **`U_centeredTestInstance`** (complete
  `TC.CenteredTestInstance`, for `TCRegimeHigh.regime2_instance`).
* Test and derivative identifications: `U_backward_data_v`, `U_backward_data_w`, `U_Dv_eq`,
  `U_Mtest_eq`, and `U_centeredTestInstance_mean` (`= W.aSecond`),
  `U_centeredTestInstance_normD_add_normM` (`= W.normSecond`).
* **C45 (`a_second_bound`)**: `a_second_bound_norm` (`|W.aSecond| ≤ 2 √ε · W.normSecond`),
  `a_second_bound` (generic bound `B`, covering both `C · b √β` and `C · b^{3/2}`), and
  `a_second_bound_twoList`.
* **C48 (`eq:rotation`, `[H33]`)**: `mul_abs_ET_re_le` (`κ |Re E T| ≤ 8 B √ε`) and
  `eq_rotation_of_a_first` (`|Re E T| ≤ (32 / 3) B √ε` for `3/4 ≤ κ`).

## Conventions & deviations

* `U_backward_data` is a `def` (since `LC.BackwardData` is a `Type`-valued structure carrying data
  and proofs) indexed by traceless Paulis `𝒜 = {H : PIdx k // H ≠ 0}`, matching
  `TCInterfaces.LowTest2`.
* `a_second_bound` is stated for a general norm bound `hS : W.normSecond ≤ B` so that both the
  two-list norm `B = C * (HP.b * Real.sqrt HP.β)` (`a_second_bound_twoList`) and the equal-budget
  norm `B = C * b ^ ((3 : ℝ) / 2)` instantiate it directly.
* `eq_rotation_of_a_first` takes `LCTableG`'s `|W.aFirst - κ * W.ET.re| ≤ 2 * B * Real.sqrt ε` as
  a hypothesis (since `LCOrders` does not import `LCTableG`), ready for `TCRegimeHigh.regime_high`.
* All statements hold for every `k : ℕ` (including `k = 0`) and every `P.L` (including `P.L = 0`).

## Main statements and proof routes

The following six lemmas give the main steps.

1. `continuous_dVA_u`: `dVA_u S p L θ = (rotGen S .zero (gate2 θ.U) (pauli L) ⊗ₖ 1) * boxA2 S p 0 0 0 θ`;
   use `continuous_boxA2`, `continuous_pair_get`, `Continuous.matrix_mul`,
   `Continuous.matrix_conjTranspose`, `Continuous.kroneckerMap` (or `continuous_matrix`).
2. `dVA_u_centered`: by `centeredIns_of_gram_of_false P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hi 0`,
   it suffices to show `(boxA2 S p 0 0 0 θ)ᴴ * dVA_u S p L θ = 0`.  Prove `FairSignDeriv`
   (`FairSignDeriv.conjTranspose_mul_eq_zero`) using the involution `σ : Lab2 k ≃ Lab2 k` that
   flips `f ↦ f + 1` on `.ord f u v` and fixes `.mark`, `.bot`, `.unused`: `rotGen S .zero` kills
   `.mark`, `.bot`, `.unused` and the outward piece of `.ord`, while on the return piece of
   `.ord f u v`, `U_{h+f}ᴴ (U_{h+f} L U_{h+f}ᴴ) U_{h+f} = L` is independent of `f` and
   `flowSign (h + f)` changes sign under `f ↦ f + 1`.
3. `BU_isHermitian`: at `P.pattern t = true`, each summand inside `compressRefEnv` is
   `(4^k)⁻¹ • 4 • (F₁ * F₂ * F₃ * F₄)` for `s < t` with `P.pattern s = false`.  Each factor is
   Hermitian (`oEnv_isHermitian`, `wtOrdSignEnv_isHermitian`, `Ui_isHermitian`, `Jref_isHermitian`,
   `Est_isHermitian`).  They pairwise commute: `F₁` commutes with `F₂, F₃, F₄` by `oEnv_comm_uSupp`,
   `wtOrdSignEnv_comm_uSupp` (`LCOrdersA`) and `op1 (.slotOut _)` preserving `(isOrd, f)`; `F₂` and
   `F₃` commute by `Jref_expand` and `USupp.commute_of_disjoint` (`boxMask P s` and `boxMask P t`
   are disjoint since `P.pattern s = false ≠ true = P.pattern t`); `F₄` commutes with `F₂, F₃` by
   `E_expand` and `USupp.commute_op1_slotOut`.
4. `BU_suppLE`: at `P.pattern t = true`, use `W.compressRefEnv_eq_set_univ` and
   `W.compressRefEnvSet_eq_of_subset` to shrink `Finset.univ` to `slotsLE P.L t`: every factor
   depends only on `r j` for `j ≤ t` (`W.Cu_past`, `W.c_past`, `W.Cv_past`, and `s < t`) and is
   `SuppLE t` (`USupp.suppLE_envToRefEnv`, `suppLE_regOp`), hence commutes with `wtEnvReg j M` for
   `j > t`.  Finish with `W.suppLE_compressRefEnvSet t`.
5. `BU_centered` (FL-23): at `P.pattern t = true`, factor out `2 • oEnv t r * (…) * oEnv t r`
   (`oEnv_comm_uSupp`, `wtOrdProjReg_mul_self`) and apply `W.coin_average t` to replace
   `compressRefEnv` by `compressRefEnvSet (Finset.univ.erase t)` with `wtOrdProjEnv t` in place of
   `oEnv t r`.  Shrink `Finset.univ.erase t` to `{j | j < t}` by `W.compressRefEnvSet_eq_of_subset`
   (since `c t r`, `Cu t r`, `oEnv s r`, `Ui s r`, `Cv s r` depend only on `r j` with `j < t`, and
   every factor commutes with `wtEnvReg j M` for `j > t`).  For each fixed record `r` and `s < t`,
   the summand `X` is `SuppLE t`, supported on ordinary labels at slot `t`, diagonal in the flip
   bit `f_t`, and negated when `f_t ↦ f_t + 1` in both row and column at slot `t` (because
   `wtOrdSignEnv t` flips sign while `USupp.dependsOnlyU` makes `Cu t r, c t r` invariant and
   `op2 .ref (.slotIn t)`, `Est s t r` act only on `u_t, v_t`).  Meanwhile, the Gram matrix
   `(branchB2 S θ (.ord f u v))ᴴ * branchB2 S θ (.ord f u' v')` is invariant under `f ↦ f + 1`
   (using `conjTranspose_gate2_mul` for `V`).  Expand `(slotOp t)ᴴ * liftRun X * slotOp t`
   entrywise and reindex the `f_t : Fin 2` sum by `f_t ↦ f_t + 1` to get `S = -S`, hence `S = 0`.
6. `U_Mtest_eq`: unfold `BackwardData.Mtest` / `ResponseSetting.Mtest`, convert the subtype sum
   over `{H : PIdx k // H ≠ 0}` to `Finset.univ.erase 0`, rewrite `outRefOp (alignGen S true H)`
   using `outRefOp_alignGen_eq` (`LCOrdersA`), commute `(wtOutRegs P S).op1 .out (pauli H)` inside
   `W.compressOut` (`wtOutRegs_op1_out_comm_lift`, `compressOut_lift`), swap the `H`-sum with the
   `r, t, s` sums, apply `W.Jout_expand s r`, and swap the `(t ∈ slotsB, s ∈ slotsA, s < t)` sums
   to `(s ∈ slotsA, t ∈ slotsB, s < t)` to match `W.Msecond`.

Private helpers go in the namespace `Indefinite.LC.LCOrdersAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### `U`-variation box derivative properties (C13(ii)) -/

section BoxDerivU

variable {k D : ℕ}

namespace LCOrdersAux

private theorem continuous_mat_entry {Θ α β : Type*} [TopologicalSpace Θ]
    {f : Θ → Matrix α β ℂ} (hf : ∀ a b, Continuous fun θ => f θ a b) : Continuous f :=
  continuous_pi fun a => continuous_pi fun b => hf a b

private theorem continuous_mat_conjTranspose_entry {Θ α β : Type*} [TopologicalSpace Θ]
    {f : Θ → Matrix α β ℂ} (hf : Continuous f) : Continuous fun θ => (f θ)ᴴ :=
  continuous_mat_entry fun a b => continuous_star.comp ((continuous_apply a).comp ((continuous_apply b).comp hf))

private theorem continuous_mat_mul {Θ α β γ : Type*} [TopologicalSpace Θ] [Fintype β]
    {f : Θ → Matrix α β ℂ} {g : Θ → Matrix β γ ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun θ => f θ * g θ :=
  continuous_mat_entry fun a c =>
    continuous_finsetSum _ fun b _ =>
      ((continuous_apply b).comp ((continuous_apply a).comp hf)).mul
        ((continuous_apply c).comp ((continuous_apply b).comp hg))

private theorem continuous_mat_kron {Θ α β γ δ : Type*} [TopologicalSpace Θ]
    {f : Θ → Matrix α β ℂ} {g : Θ → Matrix γ δ ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun θ => f θ ⊗ₖ g θ :=
  continuous_mat_entry fun ⟨a, c⟩ ⟨b, d⟩ =>
    ((continuous_apply b).comp ((continuous_apply a).comp hf)).mul
      ((continuous_apply d).comp ((continuous_apply c).comp hg))

private theorem continuous_gate2_U {k : ℕ} (h : Fin 2) :
    Continuous fun θ : Theta2 k => gate2 θ.U h :=
  continuous_subtype_val.comp ((continuous_pair_get h).comp (continuous_snd.comp continuous_fst))

private theorem continuous_rotGen_U {k D : ℕ} (S : TC.Sectors k D) (L : PIdx k) :
    Continuous fun θ : Theta2 k => rotGen S .zero (gate2 θ.U) (pauli L) := by
  refine continuous_mat_entry fun i j => ?_
  simp only [rotGen, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun h _ => continuous_const.mul ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h0, u, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h0', u', rfl⟩ | ⟨r', rfl⟩
  · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
    have hm : Continuous fun θ : Theta2 k =>
        gate2 θ.U h * pauli L * (gate2 θ.U h)ᴴ :=
      continuous_mat_mul (continuous_mat_mul (continuous_gate2_U h) continuous_const)
        (continuous_mat_conjTranspose_entry (continuous_gate2_U h))
    exact continuous_const.mul (continuous_const.mul
      ((continuous_apply u').comp ((continuous_apply u).comp hm)))
  · simp [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
  · simp [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
  · simp [TC.Sectors.coreOp]; exact continuous_const

end LCOrdersAux

/-- The `U`-derivative `dVA_u S p L` of `boxA2` at `τ = 0` is continuous in `θ`. -/
theorem continuous_dVA_u (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) :
    Continuous (dVA_u S p L) :=
  LCOrdersAux.continuous_mat_mul
    (LCOrdersAux.continuous_mat_kron (LCOrdersAux.continuous_rotGen_U S L) continuous_const)
    (continuous_boxA2 S p 0 0 0)

namespace LCOrdersAux

private def flipLab2 {k : ℕ} : Lab2 k → Lab2 k
  | .ord f u v => .ord (f + 1) u v
  | l => l

private theorem flipLab2_involutive {k : ℕ} : Function.Involutive (@flipLab2 k) := by
  intro l; cases l with
  | ord f u v =>
    have hf : f + 1 + 1 = f := by fin_cases f <;> decide
    simp [flipLab2, hf]
  | mark _ _ _ => rfl
  | bot => rfl
  | unused => rfl

private def flipLab2Equiv (k : ℕ) : Lab2 k ≃ Lab2 k :=
  Function.Involutive.toPerm flipLab2 flipLab2_involutive

private theorem flowSign_add_one (f : Fin 2) : flowSign (f + 1) = -flowSign f := by
  fin_cases f <;> simp [flowSign]

private theorem rotGen_mul_flipWire_of_ne' {k D : ℕ} (S : TC.Sectors k D)
    (x' x y : TC.Path) (hxy : x' ≠ y) (f : Fin 2)
    (R' R G : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    rotGen S x' R' K * flipWire S x y f R G a b = 0 := by
  rw [rotGen, flipWire, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem flipWire_adj_mul_rotGen_of_ne' {k D : ℕ} (S : TC.Sectors k D)
    (x y x' : TC.Path) (hxy : y ≠ x') (f : Fin 2)
    (R G R' : Fin 2 → CMatrix (TC.Dat k)) (K : CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    (flipWire S x y f R G a b)ᴴ * rotGen S x' R' K = 0 := by
  rw [flipWire, rotGen, Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun h' _ => ?_
  rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.mul_smul,
    TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
    TC.Sectors.coreOp_zero_left, smul_zero]

private theorem flipWire_adj_rotGen_flipWire {k D : ℕ} (S : TC.Sectors k D)
    (x y : TC.Path) (f : Fin 2) (R : Fin 2 → CMatrix (TC.Dat k))
    (hR : ∀ h, (R h)ᴴ * R h = 1) (K : CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    (flipWire S x y f R 1 a b)ᴴ * rotGen S y R K * flipWire S x y f R 1 a b =
      ∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
        S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
          (Matrix.single b a 1 * K * Matrix.single a b 1) := by
  have h1 : rotGen S y R K * flipWire S x y f R 1 a b =
      ∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
        S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
          (R (h + f) * K * Matrix.single a b 1) := by
    rw [rotGen, flipWire, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h + f)]
    · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one, Pi.one_apply, Matrix.mul_one]
      congr 2
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R (h + f))ᴴ (R (h + f)), hR (h + f), Matrix.one_mul]
    · intro h' _ hh'
      rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_assoc, h1, flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h]
  · rw [Matrix.mul_smul, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, Matrix.conjTranspose_mul, star_one, Pi.one_apply,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_single, star_one,
      TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
    congr 2
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R (h + f))ᴴ (R (h + f)), hR (h + f), Matrix.one_mul]
  · intro h' _ hh'
    have hne : h' + f ≠ h + f := fun heq => hh' (by
      have := congrArg (· + f) heq; fin_cases h <;> fin_cases h' <;> fin_cases f <;> simp_all)
    rw [Matrix.mul_smul, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem krausOf_dVA_u {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (L : PIdx k)
    (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (dVA_u S p L θ) l = rotGen S .zero (gate2 θ.U) (pauli L) * branchA2 S p θ l := by
  ext i j
  rw [TC.krausOf_apply, dVA_u, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single l]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
      ← TC.krausOf_apply (boxA2 S p 0 0 0 θ), boxA2_tau_zero, TC.krausOf_stine]
  · intro l' _ hne
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h

end LCOrdersAux

/-- **C45 / C13(ii)**: at every `A`-slot `i`, the `U`-derivative insertion is centered
(`S_iᴴ (∂_{U, L} S_i) = 0`), by the fair sign `x_i` of `boxA2` (L2). -/
theorem dVA_u_centered (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (L : PIdx k) {i : Fin P.L}
    (hi : P.pattern i = false) (θ : Theta2 k) :
    CenteredIns P (boxA2 S p 0 0 0 θ) (boxB2 S θ) i
      (slotOp P (Ref k) (dVA_u S p L θ) 0 i) := by
  refine centeredIns_of_gram_of_false P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hi 0 ?_
  refine FairSignDeriv.conjTranspose_mul_eq_zero ⟨LCOrdersAux.flipLab2Equiv k, fun l => ?_⟩
  rw [LCOrdersAux.krausOf_dVA_u, LCOrdersAux.krausOf_dVA_u,
    boxA2_tau_zero, TC.krausOf_stine]
  cases l with
  | ord f u v =>
    change (branchA2 S p θ (.ord (f + 1) u v))ᴴ *
        (rotGen S .zero (gate2 θ.U) (pauli L) * branchA2 S p θ (.ord (f + 1) u v)) =
      -((branchA2 S p θ (.ord f u v))ᴴ *
        (rotGen S .zero (gate2 θ.U) (pauli L) * branchA2 S p θ (.ord f u v)))
    have hterm : ∀ g : Fin 2,
        (branchA2 S p θ (.ord g u v))ᴴ *
            (rotGen S .zero (gate2 θ.U) (pauli L) * branchA2 S p θ (.ord g u v)) =
          (star (amp2 k) * amp2 k) •
            ∑ h : Fin 2, (Complex.I * (flowSign (h + g) : ℂ)) •
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                (Matrix.single v u 1 * pauli L * Matrix.single u v 1) := by
      intro g
      simp only [branchA2, Matrix.mul_smul, Matrix.mul_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.add_mul,
        LCOrdersAux.rotGen_mul_flipWire_of_ne' S .zero .zero .one (by decide),
        smul_zero, zero_add]
      rw [← Matrix.mul_assoc (flipWire S .zero .one g _ _ _ _)ᴴ,
        LCOrdersAux.flipWire_adj_mul_rotGen_of_ne' S .zero .one .zero (by decide),
        Matrix.zero_mul, smul_zero, zero_add,
        ← Matrix.mul_assoc (flipWire S .one .zero g _ _ _ _)ᴴ,
        LCOrdersAux.flipWire_adj_rotGen_flipWire S .one .zero g (gate2 θ.U)
          (conjTranspose_gate2_mul θ.U), smul_smul, mul_comm (amp2 k) (star (amp2 k))]
    rw [hterm (f + 1), hterm f, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show h + (f + 1) = (h + f) + 1 by fin_cases h <;> fin_cases f <;> decide,
      LCOrdersAux.flowSign_add_one]
    simp [mul_neg, neg_smul]
  | mark f u v =>
    change (branchA2 S p θ (.mark f u v))ᴴ *
        (rotGen S .zero (gate2 θ.U) (pauli L) * branchA2 S p θ (.mark f u v)) = _
    simp [branchA2, LCOrdersAux.rotGen_mul_flipWire_of_ne' S .zero .zero .bot (by decide)]
  | bot =>
    change (S.pathProj .bot)ᴴ * (rotGen S .zero (gate2 θ.U) (pauli L) * S.pathProj .bot) = _
    have hz : rotGen S .zero (gate2 θ.U) (pauli L) * S.pathProj .bot = 0 := by
      rw [rotGen, TC.Sectors.pathProj, Finset.sum_mul]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (by decide), TC.Sectors.coreOp_zero_left, smul_zero]
    simp [branchA2, hz]
  | unused =>
    change S.unusedProjᴴ * (rotGen S .zero (gate2 θ.U) (pauli L) * S.unusedProj) = _
    have hz : rotGen S .zero (gate2 θ.U) (pauli L) * S.unusedProj = 0 := by
      rw [rotGen, TC.Sectors.unusedProj, Finset.sum_mul]
      refine Finset.sum_eq_zero fun h _ => by simp [TC.Sectors.coreOp]
    simp [branchA2, hz]

end BoxDerivU

/-! ### `B^U_{H t}` coefficient properties (C13(i), C45) -/

section BUProps

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)

/-- Each `U`-variation slot coefficient `B^U_{H t}` is Hermitian (C45). -/
theorem BU_isHermitian (H : PIdx k) (t : Fin P.L) : (W.BU H t).IsHermitian := by
  unfold WeightData.BU
  split_ifs with hpt
  · refine LCOrdersAAux.isHermitian_sum _ fun r _ => ?_
    show ((W.sampRefEnv r)ᴴ * _ * W.sampRefEnv r).IsHermitian
    have hX : (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))).IsHermitian := by
      refine LCOrdersAAux.isHermitian_sum _ fun s hs => ?_
      have hps : P.pattern s = false := (Finset.mem_filter.mp hs).2.1
      have hlt : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      have hst : s ≠ t := fun h => by subst h; omega
      have hpne : P.pattern s ≠ P.pattern t := by rw [hps, hpt]; decide
      let F₁ := envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)
      let F₂ := envToRefEnv (W.Ui s r (pauli H)ᵀ)
      let F₃ := W.Jref t r
      let F₄ := envToRefEnv (W.Est s t r)
      have h1_h : F₁.IsHermitian := envToRefEnv_isHermitian (LCOrdersAAux.dEnv_isHermitian W s t r)
      have h2_h : F₂.IsHermitian :=
        envToRefEnv_isHermitian (W.Ui_isHermitian s r (pauli_transpose_isHermitian H))
      have h3_h : F₃.IsHermitian := W.Jref_isHermitian t r
      have h4_h : F₄.IsHermitian := envToRefEnv_isHermitian (W.Est_isHermitian hst r)
      have h12 : Commute F₁ F₂ := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (LCOrdersAAux.dEnv_comm_uSupp W s t r (W.Ui_uSupp s r _)).eq]
      have h13 : Commute F₁ F₃ := LCOrdersAAux.dEnv_comm_Jref W s t t r
      have h14 : Commute F₁ F₄ := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, (LCOrdersAAux.dEnv_comm_Est W s t hst r).eq]
      have h23 : Commute F₂ F₃ :=
        (LCOrdersAAux.Jref_comm_envToRefEnv_Ui_of_pattern_ne W hpne r _).symm
      have h24 : Commute F₂ F₄ := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, (LCOrdersAAux.Ui_comm_Est W s hst r _).eq]
      have h34 : Commute F₃ F₄ := LCOrdersAAux.Jref_comm_envToRefEnv_Est W t hst r
      have hprod := LCOrdersAAux.isHermitian_mul4 h1_h h2_h h3_h h4_h h12 h13 h14 h23 h24 h34
      show ((4 ^ k : ℂ)⁻¹ • ((4 : ℂ) • (F₁ * F₂ * F₃ * F₄)))ᴴ = _
      have h4 : star (4 : ℂ) = 4 := by norm_num
      have hN : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h4, hN, hprod.eq]
    show ((W.sampRefEnv r)ᴴ * _ * W.sampRefEnv r)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

namespace LCOrdersAux

private theorem wtEnvRegs_op1_slotIn_eq_wtEnvReg {L k : ℕ} (j : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtEnvRegs L k).op1 (.slotIn j) A =
      wtEnvReg j ((TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A) := by
  ext κ' κ
  change (TC.slotInLens j).op A κ' κ = _
  rw [TC.Lens.op_apply, wtEnvReg_apply]
  unfold TC.Lens.link TC.slotInLens TC.Lens.pi
  dsimp only
  set ℓ := (TC.HasData.inField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  cases hg' : ℓ.get (κ' j) with
  | none => split_ifs <;> simp [TC.Lens.op_apply, TC.Lens.link, hg']
  | some v' =>
    cases hg : ℓ.get (κ j) with
    | none => split_ifs <;> simp [TC.Lens.op_apply, TC.Lens.link, hg', hg]
    | some v =>
      by_cases hu : Function.update κ' j none = Function.update κ j none
      · rw [if_pos hu]
        have hiff : Function.update κ' j (ℓ.set (κ' j) v) = κ ↔ ℓ.set (κ' j) v = κ j := by
          constructor
          · intro h; simpa using congrFun h j
          · intro h; funext i
            by_cases hij : i = j
            · subst hij; simpa using h
            · have := congrFun hu i
              simpa [Function.update_of_ne hij] using this
        simp only [TC.Lens.op_apply, TC.Lens.link, hg', hg, hiff]
      · rw [if_neg hu]
        dsimp only
        rw [if_neg]
        · rfl
        · intro h; apply hu; funext i
          by_cases hij : i = j
          · subst hij; simp
          · have := congrFun h i
            simpa [Function.update_of_ne hij] using this

private theorem wtEnvRegs_op1_slotOut_eq_wtEnvReg {L k : ℕ} (j : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtEnvRegs L k).op1 (.slotOut j) A =
      wtEnvReg j ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A) := by
  ext κ' κ
  change (TC.slotOutLens j).op A κ' κ = _
  rw [TC.Lens.op_apply, wtEnvReg_apply]
  unfold TC.Lens.link TC.slotOutLens TC.Lens.pi
  dsimp only
  set ℓ := (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  cases hg' : ℓ.get (κ' j) with
  | none => split_ifs <;> simp [TC.Lens.op_apply, TC.Lens.link, hg']
  | some v' =>
    cases hg : ℓ.get (κ j) with
    | none => split_ifs <;> simp [TC.Lens.op_apply, TC.Lens.link, hg', hg]
    | some v =>
      by_cases hu : Function.update κ' j none = Function.update κ j none
      · rw [if_pos hu]
        have hiff : Function.update κ' j (ℓ.set (κ' j) v) = κ ↔ ℓ.set (κ' j) v = κ j := by
          constructor
          · intro h; simpa using congrFun h j
          · intro h; funext i
            by_cases hij : i = j
            · subst hij; simpa using h
            · have := congrFun hu i
              simpa [Function.update_of_ne hij] using this
        simp only [TC.Lens.op_apply, TC.Lens.link, hg', hg, hiff]
      · rw [if_neg hu]
        dsimp only
        rw [if_neg]
        · rfl
        · intro h; apply hu; funext i
          by_cases hij : i = j
          · subst hij; simp
          · have := congrFun h i
            simpa [Function.update_of_ne hij] using this

private theorem suppLE_envToRefEnv_wtEnvReg {L k : ℕ} {i t : Fin L} (hit : (i : ℕ) ≤ t)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    SuppLE (t : ℕ) (envToRefEnv (wtEnvReg i M)) := by
  intro r₁ r₂ κ₁ κ₂
  simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases hrr : r₁ = r₂
  · subst hrr
    simp only [↓reduceIte, wtEnvReg_apply]
    by_cases htail : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
    · rw [if_pos htail]
      have hlt : (i : ℕ) < (t : ℕ) + 1 := by omega
      have hki1 : cutEnv ((t : ℕ) + 1) κ₁ i = κ₁ i := by simp [cutEnv_apply, hlt]
      have hki2 : cutEnv ((t : ℕ) + 1) κ₂ i = κ₂ i := by simp [cutEnv_apply, hlt]
      rw [hki1, hki2]
      have hiff : (Function.update κ₁ i none = Function.update κ₂ i none) ↔
          (Function.update (cutEnv ((t : ℕ) + 1) κ₁) i none =
            Function.update (cutEnv ((t : ℕ) + 1) κ₂) i none) := by
        constructor
        · intro h; funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp only [Function.update_of_ne hji, cutEnv_apply]
            split_ifs
            · have := congrFun h j; simpa [Function.update_of_ne hji] using this
            · rfl
        · intro h; funext j
          by_cases hji : j = i
          · subst hji; simp
          · by_cases hjl : (j : ℕ) < (t : ℕ) + 1
            · have := congrFun h j
              simpa [Function.update_of_ne hji, cutEnv_apply, hjl] using this
            · simp [Function.update_of_ne hji, htail j (not_lt.mp hjl)]
      exact if_congr hiff rfl rfl
    · rw [if_neg htail, if_neg]
      intro hu; apply htail; intro j hj
      have hji : j ≠ i := fun heq => by subst heq; omega
      have := congrFun hu j
      simpa [Function.update_of_ne hji] using this
  · simp [hrr]

private theorem uSupp_comm_wtEnvReg {L k : ℕ} {mask : Fin L → Bool} {j : Fin L}
    (hj : mask j = false) (M : CMatrix (Option (Lab2 k ⊕ Lab2 k)))
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    Commute (wtEnvReg j M) X := by
  show wtEnvReg j M * X = X * wtEnvReg j M
  ext κ κ'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hp :
      (∀ i : Fin L, i ≠ j → mask i = false → κ i = κ' i) ∧
      (∀ i : Fin L, i ≠ j → mask i = true → uSkel (κ i) = uSkel (κ' i))
  · rw [Finset.sum_eq_single (Function.update κ j (κ' j)),
      Finset.sum_eq_single (Function.update κ' j (κ j))]
    · rw [wtEnvReg_apply, wtEnvReg_apply]
      have h1 : Function.update κ j none = Function.update (Function.update κ j (κ' j)) j none := by
        simp [Function.update_idem]
      have h2 : Function.update (Function.update κ' j (κ j)) j none = Function.update κ' j none := by
        simp [Function.update_idem]
      rw [if_pos h1, if_pos h2, Function.update_self, Function.update_self, mul_comm]
      congr 1
      refine hX.dependsOnlyU _ _ _ _ (fun i hi => ?_) (fun i hi => ?_)
      · by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, hp.1 i hij hi]
      · have hij : i ≠ j := fun h => by subst h; simp [hj] at hi
        simp [Function.update_of_ne hij, hp.2 i hij hi]
    · intro κ'' _ hne
      rw [wtEnvReg_apply]
      split_ifs with hu
      · have hzero : X κ κ'' = 0 := by
          by_contra hx
          have hpx := hX.preserve κ κ'' hx
          apply hne; funext i
          by_cases hij : i = j
          · subst hij; simpa using (hpx.1 i hj).symm
          · have := congrFun hu i
            simpa [Function.update_of_ne hij] using this
        rw [hzero, zero_mul]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro κ'' _ hne
      rw [wtEnvReg_apply]
      split_ifs with hu
      · have hzero : X κ'' κ' = 0 := by
          by_contra hx
          have hpx := hX.preserve κ'' κ' hx
          apply hne; funext i
          by_cases hij : i = j
          · subst hij; simpa using hpx.1 i hj
          · have := congrFun hu i
            simpa [Function.update_of_ne hij] using this.symm
        rw [hzero, mul_zero]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : ∑ κ'', wtEnvReg j M κ κ'' * X κ'' κ' = 0 :=
      Finset.sum_eq_zero fun κ'' _ => by
        rw [wtEnvReg_apply]; split_ifs with hu
        · have hz : X κ'' κ' = 0 := by
            by_contra hx; have hpx := hX.preserve κ'' κ' hx
            apply hp; refine ⟨fun i hij hi => ?_, fun i hij hi => ?_⟩
            · have h1 := congrFun hu i; simp only [Function.update_of_ne hij] at h1
              rw [h1]; exact hpx.1 i hi
            · have h1 := congrFun hu i; simp only [Function.update_of_ne hij] at h1
              rw [h1]; exact hpx.2 i hi
          rw [hz, mul_zero]
        · simp
    have hR : ∑ κ'', X κ κ'' * wtEnvReg j M κ'' κ' = 0 :=
      Finset.sum_eq_zero fun κ'' _ => by
        rw [wtEnvReg_apply]; split_ifs with hu
        · have hz : X κ κ'' = 0 := by
            by_contra hx; have hpx := hX.preserve κ κ'' hx
            apply hp; refine ⟨fun i hij hi => ?_, fun i hij hi => ?_⟩
            · have h1 := congrFun hu i; simp only [Function.update_of_ne hij] at h1
              rw [← h1]; exact hpx.1 i hi
            · have h1 := congrFun hu i; simp only [Function.update_of_ne hij] at h1
              rw [← h1]; exact hpx.2 i hi
          rw [hz, zero_mul]
        · simp
    rw [hL, hR]

private theorem comm_wtEnvReg_Jref_of_gt {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {t j : Fin P.L} (htj : (t : ℕ) < j) (r : Fin P.L → W.Sm)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (envToRefEnv (wtEnvReg j M)) (W.Jref t r) := by
  rw [W.Jref_expand]
  refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
  refine (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H) _).symm.mul_right ?_
  show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
  have hm : boxMask P t j = false := by simp [boxMask]; omega
  rw [← envToRefEnv_mul, ← envToRefEnv_mul, (uSupp_comm_wtEnvReg hm M (W.Ui_uSupp t r _)).eq]

private theorem comm_wtEnvReg_Est_of_gt {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t j : Fin P.L} (hst : (s : ℕ) < t) (htj : (t : ℕ) < j) (r : Fin P.L → W.Sm)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    Commute (wtEnvReg j M) (W.Est s t r) := by
  rw [W.E_expand (fun h => by subst h; omega)]
  refine (Commute.sum_right _ _ _ fun L _ => ?_).smul_right _
  rw [WeightData.Ds, wtEnvRegs_op1_slotOut_eq_wtEnvReg, wtEnvRegs_op1_slotOut_eq_wtEnvReg]
  exact (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).mul_right
    (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _)

private theorem suppLE_Jref {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (t : Fin P.L) (r : Fin P.L → W.Sm) : SuppLE (t : ℕ) (W.Jref t r) := by
  rw [W.Jref_expand]
  refine SuppLT.smul (SuppLT.sum _ fun H _ => ?_) _
  have h1 : SuppLE (t : ℕ) ((wtRefEnvRegs P.L k).op1 .ref (pauli H)) := by
    rw [LCOrdersAAux.wtRefEnvRegs_op1_ref_eq]
    intro r₁ r₂ κ₁ κ₂
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hκ : κ₁ = κ₂
    · subst hκ; simp
    · have htail : ¬ (∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j) ∨
          cutEnv ((t : ℕ) + 1) κ₁ ≠ cutEnv ((t : ℕ) + 1) κ₂ := by
        by_contra h; push Not at h
        apply hκ; funext j
        by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · have := congrFun h.2 j; simpa [cutEnv_apply, hlt] using this
        · exact h.1 j (not_lt.mp hlt)
      rcases htail with ht | hc
      · simp only [hκ, ↓reduceIte, mul_zero]
        rw [if_neg]
        intro h; apply ht; intro j hj; exact h j hj
      · simp [hκ, hc]
  have h2 : SuppLE (t : ℕ) (envToRefEnv (W.Ui t r (pauli H)ᵀ)) :=
    (W.Ui_uSupp t r _).suppLE_envToRefEnv fun j hj => by simp [boxMask]; omega
  exact h1.mul h2

private theorem suppLE_Est {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hst : (s : ℕ) < t) (r : Fin P.L → W.Sm) :
    SuppLE (t : ℕ) (envToRefEnv (W.Est s t r)) := by
  rw [W.E_expand (fun h => by subst h; omega), envToRefEnv_smul, envToRefEnv_sum]
  refine SuppLT.smul (SuppLT.sum _ fun L _ => ?_) _
  rw [WeightData.Ds, envToRefEnv_mul, wtEnvRegs_op1_slotOut_eq_wtEnvReg,
    wtEnvRegs_op1_slotOut_eq_wtEnvReg]
  exact (suppLE_envToRefEnv_wtEnvReg (by omega : (s : ℕ) ≤ t) _).mul
    (suppLE_envToRefEnv_wtEnvReg le_rfl _)

private theorem BU_summand_congr {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s t : Fin P.L} (hst : (s : ℕ) < t) {r r' : Fin P.L → W.Sm}
    (hr : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j) :
    W.oEnv s r = W.oEnv s r' ∧
      W.Ui s r = W.Ui s r' ∧
      W.Jref t r = W.Jref t r' ∧
      W.Est s t r = W.Est s t r' := by
  refine ⟨by simp [WeightData.oEnv, hr s hst], ?_, ?_, ?_⟩
  · funext Q
    simp only [WeightData.Ui, W.c_past s r r' (fun j hj => hr j (hj.trans hst)),
      W.Cu_past s r r' (fun j hj => hr j (hj.trans hst))]
  · simp only [WeightData.Jref, W.c_past t r r' hr, W.Cu_past t r r' hr]
  · simp only [WeightData.Est, WeightData.Rs,
      W.Cv_past s r r' (fun j hj => hr j (hj.trans hst))]

end LCOrdersAux

/-- Each `U`-variation slot coefficient `B^U_{H t}` is supported up to slot `t` (C45):
later sample measurements cancel by `compressRefEnvSet_eq_of_subset`. -/
theorem BU_suppLE (H : PIdx k) (t : Fin P.L) : SuppLE (t : ℕ) (W.BU H t) := by
  unfold WeightData.BU
  split_ifs with hpt
  · let X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k) := fun r =>
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))
    change SuppLE (t : ℕ) (W.compressRefEnv X)
    rw [W.compressRefEnv_eq_set_univ,
      W.compressRefEnvSet_eq_of_subset (Finset.subset_univ (slotsLE P.L t)) X]
    · refine W.suppLE_compressRefEnvSet t (fun j hj => (Finset.mem_filter.mp hj).2) X fun r => ?_
      refine SuppLT.sum _ fun s hs => ?_
      have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      refine SuppLT.smul (SuppLT.smul ?_ _) _
      have ho : ∀ i : Fin P.L, (i : ℕ) ≤ t → SuppLE (t : ℕ) (envToRefEnv (W.oEnv i r)) := by
        intro i hi; unfold WeightData.oEnv; split_ifs
        · exact LCOrdersAux.suppLE_envToRefEnv_wtEnvReg hi _
        · rw [envToRefEnv_zero]; exact fun _ _ _ _ => by simp
      have hD : SuppLE (t : ℕ)
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) := by
        simp only [envToRefEnv_mul]
        exact (((ho s hst.le).mul (ho t le_rfl)).mul
          (LCOrdersAux.suppLE_envToRefEnv_wtEnvReg hst.le _)).mul
          (LCOrdersAux.suppLE_envToRefEnv_wtEnvReg le_rfl _)
      have hU : SuppLE (t : ℕ) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) :=
        (W.Ui_uSupp s r _).suppLE_envToRefEnv fun j hj => by simp [boxMask]; omega
      exact ((hD.mul hU).mul (LCOrdersAux.suppLE_Jref W t r)).mul
        (LCOrdersAux.suppLE_Est W hst r)
    · intro r r' hle _
      have hr : ∀ j : Fin P.L, (j : ℕ) ≤ t → r j = r' j := fun j hj =>
        hle j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      refine Finset.sum_congr rfl fun s hs => ?_
      have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      obtain ⟨h1, h2, h3, h4⟩ := LCOrdersAux.BU_summand_congr W hst fun j hj => hr j hj.le
      have ho : W.oEnv t r = W.oEnv t r' := by simp [WeightData.oEnv, hr t le_rfl]
      rw [h1, ho, h2, h3, h4]
    · intro r j _ hjnot M
      have htj : (t : ℕ) < j := by
        by_contra hle; push Not at hle
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      refine Commute.sum_right _ _ _ fun s hs => ?_
      have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      refine Commute.smul_right (Commute.smul_right ?_ _) _
      have hc_o : ∀ i : Fin P.L, (i : ℕ) ≤ t →
          Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.oEnv i r)) := by
        intro i hi; unfold WeightData.oEnv; split_ifs
        · show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
          rw [wtOrdProjEnv, ← envToRefEnv_mul, ← envToRefEnv_mul,
            (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).eq]
        · rw [envToRefEnv_zero]; exact Commute.zero_right _
      have hc_sg : ∀ i : Fin P.L, (i : ℕ) ≤ t →
          Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (wtOrdSignEnv i)) := by
        intro i hi
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [wtOrdSignEnv, ← envToRefEnv_mul, ← envToRefEnv_mul,
          (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).eq]
      have hc_D : Commute (envToRefEnv (wtEnvReg j M))
          (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) := by
        simp only [envToRefEnv_mul]
        exact (((hc_o s hst.le).mul_right (hc_o t le_rfl)).mul_right
          (hc_sg s hst.le)).mul_right (hc_sg t le_rfl)
      have hc_U : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        have hm : boxMask P s j = false := by simp [boxMask]; omega
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (LCOrdersAux.uSupp_comm_wtEnvReg hm M (W.Ui_uSupp s r _)).eq]
      have hc_J : Commute (envToRefEnv (wtEnvReg j M)) (W.Jref t r) :=
        LCOrdersAux.comm_wtEnvReg_Jref_of_gt W htj r M
      have hc_E : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.Est s t r)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (LCOrdersAux.comm_wtEnvReg_Est_of_gt W hst htj r M).eq]
      exact ((hc_D.mul_right hc_U).mul_right hc_J).mul_right hc_E
  · exact fun _ _ _ _ => by simp

namespace LCOrdersAux

theorem indepH'_wtRefEnvRegs_op1_ref {L k : ℕ} (A : CMatrix (TC.Dat k)) :
    IndepH' ((wtRefEnvRegs L k).op1 .ref A) := by
  have h : (wtRefEnvRegs L k).op1 .ref A =
      ((1 : CMatrix (Fin 2)) ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2)))) ⊗ₖ (1 : CMatrix (Env2 L k)) := by
    rw [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, wtRefDataLens, TC.Lens.op_snd, TC.Lens.op_fst,
      TC.Lens.op_whole]
  rw [h]
  exact indepH'_kron 1 A 1

theorem indepH'_Jref {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (i : Fin P.L) (r : Fin P.L → W.Sm) : IndepH' (W.Jref i r) := by
  rw [W.Jref_expand]
  refine IndepH'.smul (IndepH'.sum _ fun H _ => ?_) _
  exact (indepH'_wtRefEnvRegs_op1_ref (pauli H)).mul (indepH'_envToRefEnv _)

end LCOrdersAux

/-- Each `U`-variation slot coefficient `B^U_{H t}` is independent of the reference qubit `h'`
(hence commutes with `Z_{h'}` and `X_{h'}`). -/
theorem BU_indepH' (H : PIdx k) (t : Fin P.L) : IndepH' (W.BU H t) := by
  unfold WeightData.BU
  split_ifs
  · unfold WeightData.compressRefEnv WeightData.sampRefEnv
    refine IndepH'.sum _ fun r _ => ?_
    refine ((indepH'_envToRefEnv _).conjTranspose.mul ?_).mul (indepH'_envToRefEnv _)
    refine IndepH'.sum _ fun s _ => ?_
    refine IndepH'.smul (IndepH'.smul ?_ _) _
    exact (((indepH'_envToRefEnv _).mul (indepH'_envToRefEnv _)).mul
      (LCOrdersAux.indepH'_Jref W t r)).mul (indepH'_envToRefEnv _)
  · exact indepH'_zero

namespace LCOrdersAux

private def flipOpt {k : ℕ} : Option (Lab2 k ⊕ Lab2 k) → Option (Lab2 k ⊕ Lab2 k)
  | some (Sum.inl l) => some (Sum.inl (flipLab2 l))
  | some (Sum.inr l) => some (Sum.inr (flipLab2 l))
  | none => none

private theorem flipOpt_involutive {k : ℕ} : Function.Involutive (@flipOpt k) := by
  intro c; rcases c with _ | (l | l)
  · rfl
  · simp [flipOpt, flipLab2_involutive l]
  · simp [flipOpt, flipLab2_involutive l]

private def flipSlot {L k : ℕ} (t : Fin L) (κ : Env2 L k) : Env2 L k :=
  Function.update κ t (flipOpt (κ t))

private theorem flipSlot_involutive {L k : ℕ} (t : Fin L) : Function.Involutive (@flipSlot L k t) := by
  intro κ; funext j
  by_cases hj : j = t
  · subst hj; simp only [flipSlot, Function.update_self]; exact flipOpt_involutive (κ j)
  · simp [flipSlot, Function.update_of_ne hj]

private def flipSlotEquiv {L k : ℕ} (t : Fin L) : Env2 L k ≃ Env2 L k :=
  Function.Involutive.toPerm (flipSlot t) (flipSlot_involutive t)

private theorem uSkel_flipOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    uSkel (flipOpt c) = flipOpt (uSkel c) := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem uVal_flipOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    uVal (flipOpt c) = uVal c := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem ordBF_flipOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    LCOrdersAAux.ordBF (flipOpt c) = (LCOrdersAAux.ordBF c).map fun p => (p.1, p.2 + 1) := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem flipOpt_isOrdSome {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    (LCOrdersAAux.ordBF (flipOpt c)).isSome = (LCOrdersAAux.ordBF c).isSome := by
  rw [ordBF_flipOpt]; simp

private theorem wtOrdSign_flipOpt {k : ℕ} (c : Option (Lab2 k ⊕ Lab2 k)) :
    (match LCOrdersAAux.ordBF (flipOpt c) with | some (_, f) => (flowSign f : ℂ) | none => 0) =
      -(match LCOrdersAAux.ordBF c with | some (_, f) => (flowSign f : ℂ) | none => 0) := by
  rw [ordBF_flipOpt]
  cases LCOrdersAAux.ordBF c with
  | none => simp
  | some p => simp [flowSign_add_one]

private def FlipInv {L k : ℕ} (t : Fin L) (X : CMatrix (RefEnv2 L k)) : Prop :=
  ∀ r₁ r₂ κ₁ κ₂, X (r₁, flipSlot t κ₁) (r₂, flipSlot t κ₂) = X (r₁, κ₁) (r₂, κ₂)

private def FlipOdd {L k : ℕ} (t : Fin L) (X : CMatrix (RefEnv2 L k)) : Prop :=
  ∀ r₁ r₂ κ₁ κ₂, X (r₁, flipSlot t κ₁) (r₂, flipSlot t κ₂) = -X (r₁, κ₁) (r₂, κ₂)

private def OrdBFDiag {L k : ℕ} (t : Fin L) (X : CMatrix (RefEnv2 L k)) : Prop :=
  ∀ r₁ r₂ κ₁ κ₂, X (r₁, κ₁) (r₂, κ₂) ≠ 0 →
    LCOrdersAAux.ordBF (κ₁ t) = LCOrdersAAux.ordBF (κ₂ t)

private theorem FlipInv.add {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : FlipInv t X) (hY : FlipInv t Y) : FlipInv t (X + Y) :=
  fun r₁ r₂ κ₁ κ₂ => by simp [hX r₁ r₂ κ₁ κ₂, hY r₁ r₂ κ₁ κ₂]

private theorem FlipInv.smul {L k : ℕ} {t : Fin L} {X : CMatrix (RefEnv2 L k)}
    (hX : FlipInv t X) (z : ℂ) : FlipInv t (z • X) :=
  fun r₁ r₂ κ₁ κ₂ => by simp [hX r₁ r₂ κ₁ κ₂]

private theorem FlipInv.zero {L k : ℕ} (t : Fin L) : FlipInv t (0 : CMatrix (RefEnv2 L k)) :=
  fun _ _ _ _ => rfl

private theorem FlipInv.sum {ι : Type*} {L k : ℕ} {t : Fin L} (s : Finset ι)
    {X : ι → CMatrix (RefEnv2 L k)} (hX : ∀ i ∈ s, FlipInv t (X i)) :
    FlipInv t (∑ i ∈ s, X i) :=
  Finset.sum_induction X (FlipInv t) (fun _ _ => FlipInv.add) (FlipInv.zero t) hX

private theorem FlipInv.conjTranspose {L k : ℕ} {t : Fin L} {X : CMatrix (RefEnv2 L k)}
    (hX : FlipInv t X) : FlipInv t Xᴴ :=
  fun r₁ r₂ κ₁ κ₂ => by simp [Matrix.conjTranspose_apply, hX r₂ r₁ κ₂ κ₁]

private theorem FlipInv.mul {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : FlipInv t X) (hY : FlipInv t Y) : FlipInv t (X * Y) := by
  intro r₁ r₂ κ₁ κ₂
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Ref k)) (flipSlotEquiv t))]
  exact Finset.sum_congr rfl fun ⟨r, κ⟩ _ => by
    change X (r₁, flipSlot t κ₁) (r, flipSlot t κ) * Y (r, flipSlot t κ) (r₂, flipSlot t κ₂) = _
    rw [hX, hY]

private theorem FlipOdd.add {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : FlipOdd t X) (hY : FlipOdd t Y) : FlipOdd t (X + Y) :=
  fun r₁ r₂ κ₁ κ₂ => by simp [hX r₁ r₂ κ₁ κ₂, hY r₁ r₂ κ₁ κ₂]; ring

private theorem FlipOdd.smul {L k : ℕ} {t : Fin L} {X : CMatrix (RefEnv2 L k)}
    (hX : FlipOdd t X) (z : ℂ) : FlipOdd t (z • X) :=
  fun r₁ r₂ κ₁ κ₂ => by simp [hX r₁ r₂ κ₁ κ₂]

private theorem FlipOdd.zero {L k : ℕ} (t : Fin L) : FlipOdd t (0 : CMatrix (RefEnv2 L k)) :=
  fun _ _ _ _ => by simp

private theorem FlipOdd.sum {ι : Type*} {L k : ℕ} {t : Fin L} (s : Finset ι)
    {X : ι → CMatrix (RefEnv2 L k)} (hX : ∀ i ∈ s, FlipOdd t (X i)) :
    FlipOdd t (∑ i ∈ s, X i) :=
  Finset.sum_induction X (FlipOdd t) (fun _ _ => FlipOdd.add) (FlipOdd.zero t) hX

private theorem FlipInv.mul_odd {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : FlipInv t X) (hY : FlipOdd t Y) : FlipOdd t (X * Y) := by
  intro r₁ r₂ κ₁ κ₂
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Ref k)) (flipSlotEquiv t))]
  exact Finset.sum_congr rfl fun ⟨r, κ⟩ _ => by
    change X (r₁, flipSlot t κ₁) (r, flipSlot t κ) * Y (r, flipSlot t κ) (r₂, flipSlot t κ₂) = _
    rw [hX, hY, mul_neg]

private theorem FlipOdd.mul_inv {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : FlipOdd t X) (hY : FlipInv t Y) : FlipOdd t (X * Y) := by
  intro r₁ r₂ κ₁ κ₂
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Ref k)) (flipSlotEquiv t))]
  exact Finset.sum_congr rfl fun ⟨r, κ⟩ _ => by
    change X (r₁, flipSlot t κ₁) (r, flipSlot t κ) * Y (r, flipSlot t κ) (r₂, flipSlot t κ₂) = _
    rw [hX, hY, neg_mul]

private theorem OrdBFDiag.add {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : OrdBFDiag t X) (hY : OrdBFDiag t Y) : OrdBFDiag t (X + Y) := by
  intro r₁ r₂ κ₁ κ₂ h
  by_cases hx : X (r₁, κ₁) (r₂, κ₂) = 0
  · exact hY r₁ r₂ κ₁ κ₂ (by simpa [hx] using h)
  · exact hX r₁ r₂ κ₁ κ₂ hx

private theorem OrdBFDiag.smul {L k : ℕ} {t : Fin L} {X : CMatrix (RefEnv2 L k)}
    (hX : OrdBFDiag t X) (z : ℂ) : OrdBFDiag t (z • X) :=
  fun r₁ r₂ κ₁ κ₂ h => hX r₁ r₂ κ₁ κ₂ (right_ne_zero_of_mul h)

private theorem OrdBFDiag.zero {L k : ℕ} (t : Fin L) : OrdBFDiag t (0 : CMatrix (RefEnv2 L k)) :=
  fun _ _ _ _ h => absurd rfl h

private theorem OrdBFDiag.sum {ι : Type*} {L k : ℕ} {t : Fin L} (s : Finset ι)
    {X : ι → CMatrix (RefEnv2 L k)} (hX : ∀ i ∈ s, OrdBFDiag t (X i)) :
    OrdBFDiag t (∑ i ∈ s, X i) :=
  Finset.sum_induction X (OrdBFDiag t) (fun _ _ => OrdBFDiag.add) (OrdBFDiag.zero t) hX

private theorem OrdBFDiag.conjTranspose {L k : ℕ} {t : Fin L} {X : CMatrix (RefEnv2 L k)}
    (hX : OrdBFDiag t X) : OrdBFDiag t Xᴴ :=
  fun r₁ r₂ κ₁ κ₂ h => (hX r₂ r₁ κ₂ κ₁ (by simpa [Matrix.conjTranspose_apply] using h)).symm

private theorem OrdBFDiag.mul {L k : ℕ} {t : Fin L} {X Y : CMatrix (RefEnv2 L k)}
    (hX : OrdBFDiag t X) (hY : OrdBFDiag t Y) : OrdBFDiag t (X * Y) := by
  intro r₁ r₂ κ₁ κ₂ h
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨r, κ⟩, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hX r₁ r κ₁ κ (left_ne_zero_of_mul hne)).trans (hY r r₂ κ κ₂ (right_ne_zero_of_mul hne))

private theorem flipInv_envToRefEnv_wtEnvReg_ne {L k : ℕ} {j t : Fin L} (hjt : j ≠ t)
    (M : CMatrix (Option (Lab2 k ⊕ Lab2 k))) :
    FlipInv t (envToRefEnv (wtEnvReg j M)) ∧ OrdBFDiag t (envToRefEnv (wtEnvReg j M)) := by
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, wtEnvReg_apply,
      flipSlot, Function.update_of_ne hjt]
    have hiff : (Function.update (Function.update κ₁ t (flipOpt (κ₁ t))) j none =
        Function.update (Function.update κ₂ t (flipOpt (κ₂ t))) j none) ↔
        (Function.update κ₁ j none = Function.update κ₂ j none) := by
      constructor <;> intro h <;> funext i
      · by_cases hij : i = j
        · subst hij; simp
        · by_cases hit : i = t
          · subst hit
            have := congrFun h i
            simp only [Function.update_of_ne hij, Function.update_self] at this
            simpa [Function.update_of_ne hij] using flipOpt_involutive.injective this
          · have := congrFun h i
            simpa [Function.update_of_ne hij, Function.update_of_ne hit] using this
      · by_cases hij : i = j
        · subst hij; simp
        · by_cases hit : i = t
          · subst hit
            have := congrFun h i
            simp only [Function.update_of_ne hij] at this
            simp [Function.update_of_ne hij, this]
          · have := congrFun h i
            simpa [Function.update_of_ne hij, Function.update_of_ne hit] using this
    exact congrArg _ (if_congr hiff rfl rfl)
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, wtEnvReg_apply] at h
    have hne : Function.update κ₁ j none = Function.update κ₂ j none := by
      by_contra hc; simp [hc] at h
    have := congrFun hne t
    simpa [Function.update_of_ne (Ne.symm hjt)] using congrArg LCOrdersAAux.ordBF this

private theorem flipInv_envToRefEnv_sampEnvSet {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {I : Finset (Fin P.L)} {t : Fin P.L} (htI : t ∉ I) (r : Fin P.L → W.Sm) :
    FlipInv t (envToRefEnv (W.sampEnvSet I r)) ∧ OrdBFDiag t (envToRefEnv (W.sampEnvSet I r)) := by
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply]
    congr 1
    simp only [WeightData.sampEnvSet, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjt : j = t
    · subst hjt
      simp only [htI, ↓reduceIte, flipSlot, Function.update_self, Matrix.one_apply,
        flipOpt_involutive.injective.eq_iff]
    · simp only [flipSlot, Function.update_of_ne hjt]
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply] at h
    have hp := right_ne_zero_of_mul h
    simp only [WeightData.sampEnvSet, Matrix.of_apply] at hp
    have hkt : (1 : CMatrix (Option (Lab2 k ⊕ Lab2 k))) (κ₁ t) (κ₂ t) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp hp t (Finset.mem_univ t)
      simpa [htI] using this
    by_cases heq : κ₁ t = κ₂ t
    · rw [heq]
    · exact absurd (Matrix.one_apply_ne heq) hkt

private theorem flipInv_envToRefEnv_uSupp_clean {L k : ℕ} {mask : Fin L → Bool} (t : Fin L)
    {X : CMatrix (Env2 L k)} (hX : USupp mask X) :
    FlipInv t (envToRefEnv X) ∧ OrdBFDiag t (envToRefEnv X) := by
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply]
    congr 1
    by_cases hp :
        (∀ j : Fin L, mask j = false → κ₁ j = κ₂ j) ∧
        (∀ j : Fin L, mask j = true → uSkel (κ₁ j) = uSkel (κ₂ j))
    · refine hX.dependsOnlyU _ _ _ _ (fun j hj => ?_) (fun j hj => ?_)
      · by_cases hjt : j = t
        · subst hjt; simp [flipSlot, hp.1 j hj]
        · simp [flipSlot, Function.update_of_ne hjt, hp.1 j hj]
      · by_cases hjt : j = t
        · subst hjt
          simp [flipSlot, uSkel_flipOpt, uVal_flipOpt, hp.2 j hj]
        · simp [flipSlot, Function.update_of_ne hjt, hp.2 j hj]
    · have h1 : X (flipSlot t κ₁) (flipSlot t κ₂) = 0 := by
        by_contra hx
        have hpx := hX.preserve _ _ hx
        apply hp; refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have := hpx.1 j hj
          by_cases hjt : j = t
          · subst hjt
            simp only [flipSlot, Function.update_self, flipOpt_involutive.injective.eq_iff] at this
            exact this
          · simpa [flipSlot, Function.update_of_ne hjt] using this
        · have := hpx.2 j hj
          by_cases hjt : j = t
          · subst hjt
            simp only [flipSlot, Function.update_self, uSkel_flipOpt,
              flipOpt_involutive.injective.eq_iff] at this
            exact this
          · simpa [flipSlot, Function.update_of_ne hjt] using this
      have h2 : X κ₁ κ₂ = 0 := by by_contra hx; exact hp (hX.preserve _ _ hx)
      rw [h1, h2]
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply] at h
    have hp := hX.preserve κ₁ κ₂ (right_ne_zero_of_mul h)
    cases hm : mask t
    · exact congrArg LCOrdersAAux.ordBF (hp.1 t hm)
    · exact LCOrdersAAux.ordBF_eq_of_uSkel_eq (hp.2 t hm)

private theorem flipInv_envToRefEnv_op1_slotIn {L k : ℕ} (t : Fin L) (A : CMatrix (TC.Dat k)) :
    FlipInv t (envToRefEnv ((wtEnvRegs L k).op1 (.slotIn t) A)) ∧
      OrdBFDiag t (envToRefEnv ((wtEnvRegs L k).op1 (.slotIn t) A)) := by
  have hU : USupp (fun j => decide (j = t)) ((wtEnvRegs L k).op1 (.slotIn t) A) :=
    uSupp_op1_slotIn (by simp) A
  refine ⟨fun r₁ r₂ κ₁ κ₂ => ?_, (flipInv_envToRefEnv_uSupp_clean t hU).2⟩
  simp only [envToRefEnv, Matrix.kroneckerMap_apply]
  congr 1
  rw [wtEnvRegs_op1_slotIn_eq_wtEnvReg, wtEnvReg_apply, wtEnvReg_apply]
  have hup : ∀ κ : Env2 L k, Function.update (flipSlot t κ) t none = Function.update κ t none :=
    fun κ => by simp [flipSlot, Function.update_idem]
  rw [hup, hup]
  split_ifs
  · simp only [flipSlot, Function.update_self]
    set c₁ := κ₁ t; set c₂ := κ₂ t
    rcases c₁ with _ | (l₁ | l₁) <;> rcases c₂ with _ | (l₂ | l₂)
    · rfl
    · cases l₂ <;> rfl
    · cases l₂ <;> rfl
    · cases l₁ <;> rfl
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.inField, TC.Lens.sum, Lab2.uField]
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.inField, TC.Lens.sum, Lab2.uField]
    · cases l₁ <;> rfl
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.inField, TC.Lens.sum, Lab2.uField]
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.inField, TC.Lens.sum, Lab2.uField]
  · rfl

private theorem flipInv_envToRefEnv_op1_slotOut {L k : ℕ} (t : Fin L) (A : CMatrix (TC.Dat k)) :
    FlipInv t (envToRefEnv ((wtEnvRegs L k).op1 (.slotOut t) A)) ∧
      OrdBFDiag t (envToRefEnv ((wtEnvRegs L k).op1 (.slotOut t) A)) := by
  have hop : ∀ c₁ c₂ : Option (Lab2 k ⊕ Lab2 k),
      (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A (flipOpt c₁) (flipOpt c₂) =
        (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A c₁ c₂ ∧
      ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option.op A c₁ c₂ ≠ 0 →
        LCOrdersAAux.ordBF c₁ = LCOrdersAAux.ordBF c₂) := by
    intro c₁ c₂
    rcases c₁ with _ | (l₁ | l₁) <;> rcases c₂ with _ | (l₂ | l₂)
    · simp [flipOpt, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
    · cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
        TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
        TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₁ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
        TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField, LCOrdersAAux.ordBF]
      intro hne; split_ifs at hne <;> simp_all
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₁ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option,
        TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · cases l₁ <;> cases l₂ <;> simp [flipOpt, flipLab2, TC.Lens.op_apply, TC.Lens.link,
        TC.Lens.option, TC.HasData.outField, TC.Lens.sum, Lab2.vField, LCOrdersAAux.ordBF]
      intro hne; split_ifs at hne <;> simp_all
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply]
    congr 1
    rw [wtEnvRegs_op1_slotOut_eq_wtEnvReg, wtEnvReg_apply, wtEnvReg_apply]
    have hup : ∀ κ : Env2 L k, Function.update (flipSlot t κ) t none = Function.update κ t none :=
      fun κ => by simp [flipSlot, Function.update_idem]
    rw [hup, hup]
    split_ifs
    · simp only [flipSlot, Function.update_self]; exact (hop _ _).1
    · rfl
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply] at h
    have hw := right_ne_zero_of_mul h
    rw [wtEnvRegs_op1_slotOut_eq_wtEnvReg, wtEnvReg_apply] at hw
    split_ifs at hw
    · exact (hop _ _).2 hw
    · exact absurd rfl hw

private theorem flipInv_wtOrdProjEnv_t {L k : ℕ} (t : Fin L) :
    FlipInv t (envToRefEnv (wtOrdProjEnv (L := L) (k := k) t)) ∧
      OrdBFDiag t (envToRefEnv (wtOrdProjEnv (L := L) (k := k) t)) := by
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, LCOrdersAAux.wtOrdProjEnv_eq_diagonal,
      Matrix.diagonal_apply]
    congr 1
    by_cases h : κ₁ = κ₂
    · subst h; simp [flipSlot, flipOpt_isOrdSome]
    · have hne : flipSlot t κ₁ ≠ flipSlot t κ₂ :=
        fun heq => h ((flipSlot_involutive t).injective heq)
      simp [h, hne]
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, LCOrdersAAux.wtOrdProjEnv_eq_diagonal,
      Matrix.diagonal_apply] at h
    have heq : κ₁ = κ₂ := by
      by_contra hne; simp [hne] at h
    rw [heq]

private theorem flipOdd_wtOrdSignEnv_t {L k : ℕ} (t : Fin L) :
    FlipOdd t (envToRefEnv (wtOrdSignEnv (L := L) (k := k) t)) ∧
      OrdBFDiag t (envToRefEnv (wtOrdSignEnv (L := L) (k := k) t)) := by
  constructor
  · intro r₁ r₂ κ₁ κ₂
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, LCOrdersAAux.wtOrdSignEnv_eq_diagonal,
      Matrix.diagonal_apply]
    by_cases h : κ₁ = κ₂
    · subst h
      simp only [↓reduceIte, flipSlot, Function.update_self, ordBF_flipOpt]
      cases LCOrdersAAux.ordBF (κ₁ t) with
      | none => simp
      | some p => simp [flowSign_add_one]
    · have hne : flipSlot t κ₁ ≠ flipSlot t κ₂ :=
        fun heq => h ((flipSlot_involutive t).injective heq)
      simp [h, hne]
  · intro r₁ r₂ κ₁ κ₂ h
    simp only [envToRefEnv, Matrix.kroneckerMap_apply, LCOrdersAAux.wtOrdSignEnv_eq_diagonal,
      Matrix.diagonal_apply] at h
    have heq : κ₁ = κ₂ := by
      by_contra hne; simp [hne] at h
    rw [heq]

private theorem branchB2_gram_flip {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k)
    (f : Fin 2) (u v u' v' : TC.Dat k) :
    (branchB2 S θ (.ord (f + 1) u v))ᴴ * branchB2 S θ (.ord (f + 1) u' v') =
      (branchB2 S θ (.ord f u v))ᴴ * branchB2 S θ (.ord f u' v') := by
  have hgram : ∀ g : Fin 2,
      (branchB2 S θ (.ord g u v))ᴴ * branchB2 S θ (.ord g u' v') =
        (star (amp2 k) * amp2 k) •
          ((∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              (Matrix.single u v 1 * Matrix.single v' u' 1)) +
           (∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
              ((gate2 θ.G h)ᴴ * Matrix.single v u 1 * Matrix.single u' v' 1 * gate2 θ.G h))) := by
    intro g
    have hcross : ∀ (x₁ y₁ x₂ y₂ : TC.Path) (hxy : y₁ ≠ y₂)
        (R₁ G₁ R₂ G₂ : Fin 2 → CMatrix (TC.Dat k)) (a₁ b₁ a₂ b₂ : TC.Dat k),
        (flipWire S x₁ y₁ g R₁ G₁ a₁ b₁)ᴴ * flipWire S x₂ y₂ g R₂ G₂ a₂ b₂ = 0 := by
      intro x₁ y₁ x₂ y₂ hxy R₁ G₁ R₂ G₂ a₁ b₁ a₂ b₂
      rw [flipWire, flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun h' _ => ?_
      rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
        TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
        TC.Sectors.coreOp_zero_left]
    have hsame : ∀ (x y : TC.Path) (R G : Fin 2 → CMatrix (TC.Dat k))
        (hR : ∀ h, (R h)ᴴ * R h = 1) (a₁ b₁ a₂ b₂ : TC.Dat k),
        (flipWire S x y g R G a₁ b₁)ᴴ * flipWire S x y g R G a₂ b₂ =
          ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
            ((G h)ᴴ * Matrix.single b₁ a₁ 1 * Matrix.single a₂ b₂ 1 * G h) := by
      intro x y R G hR a₁ b₁ a₂ b₂
      rw [flipWire, flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single h]
      · rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
          Matrix.conjTranspose_single, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R (h + g))ᴴ (R (h + g)), hR (h + g), Matrix.one_mul]
      · intro h' _ hh'
        have hne : h + g ≠ h' + g := fun heq => hh' (by
          fin_cases h <;> fin_cases h' <;> fin_cases g <;> simp_all)
        rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
          Matrix.conjTranspose_single, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne _ _ _ _ hne, TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [branchB2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      hcross .zero .one .one .zero (by decide), hcross .one .zero .zero .one (by decide),
      add_zero, zero_add]
    rw [hsame .zero .one 1 1 (fun _ => by simp) v u v' u',
      hsame .one .zero (gate2 θ.V) (gate2 θ.G) (conjTranspose_gate2_mul θ.V) u v u' v']
    simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_smul, mul_comm (amp2 k) (star (amp2 k))]
  rw [hgram (f + 1), hgram f]

private theorem centeredTest_of_flipOdd_ord {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {t : Fin P.L} (ht : P.pattern t = true)
    (θ : Theta2 k) (X : CMatrix (RefEnv2 P.L k))
    (hodd : FlipOdd t X) (hdiag : OrdBFDiag t X)
    (hsupp : ∀ r₁ r₂ κ₁ κ₂, X (r₁, κ₁) (r₂, κ₂) ≠ 0 → (LCOrdersAAux.ordBF (κ₁ t)).isSome = true) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t X := by
  ext ⟨⟨y₁, m₁⟩, r₁, κ₁⟩ ⟨⟨y₂, m₂⟩, r₂, κ₂⟩
  rw [Matrix.zero_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcol : ∀ (ω : Omega2 P k),
      ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P X)
          ((y₁, m₁), r₁, κ₁) ω =
        if ω.1.2 = m₁ ∧ κ₁ t = none then
          ∑ l₁ : Lab2 k,
            star (branchB2 S θ l₁ ω.1.1 y₁) *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁))) (ω.2.1, ω.2.2)
        else 0 := by
    intro ⟨⟨x, m⟩, r, κ⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hm : m = m₁
    · subst hm
      by_cases hk1 : κ₁ t = none
      · rw [if_pos ⟨rfl, hk1⟩]
        rw [Finset.sum_eq_single (x, m)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
          · have hsub : ∑ κ' : Env2 P.L k,
                (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ
                    ((y₁, m), r₁, κ₁) ((x, m), r₁, κ') *
                  liftRun P X ((x, m), r₁, κ') ((x, m), r, κ) =
                ∑ l₁ : Lab2 k,
                  star (branchB2 S θ l₁ x y₁) *
                    X (r₁, Function.update κ₁ t (some (Sum.inr l₁))) (r, κ) := by
              have hsum_opt : ∀ f : Env2 P.L k → ℂ,
                  (∀ κ', Function.update κ' t none ≠ κ₁ → f κ' = 0) →
                  ∑ κ', f κ' = ∑ w : Option (Lab2 k ⊕ Lab2 k), f (Function.update κ₁ t w) := by
                intro f hf
                have hinj : Function.Injective (Function.update κ₁ t) := fun w₁ w₂ h => by
                  simpa using congrFun h t
                refine (Fintype.sum_of_injective _ hinj _ _ (fun κ' hκ' => hf κ' fun heq =>
                  hκ' ⟨κ' t, by
                    funext j
                    by_cases hj : j = t
                    · subst hj; simp
                    · simpa [Function.update_of_ne hj] using (congrFun heq j).symm⟩)
                  (fun _ => rfl)).symm
              rw [hsum_opt _ fun κ' hne => by
                simp [Matrix.conjTranspose_apply, slotOp_apply, hne]]
              have hu1 : Function.update κ₁ t none = κ₁ := by rw [← hk1, Function.update_eq_self]
              simp only [Fintype.sum_option, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
                slotOp_apply, Function.update_idem, Function.update_self, hu1, liftRun_apply,
                TC.Protocol.slotKraus, ht, krausOf_boxB2,
                TC.Protocol.boxKraus, Sum.elim_inl, Sum.elim_inr,
                Option.elim_none, Option.elim_some, Matrix.zero_apply,
                star_zero, zero_mul, zero_add, and_self, ↓reduceIte, Finset.sum_const_zero]
            exact hsub
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun κ' _ => by
              simp [Matrix.conjTranspose_apply, slotOp_apply, hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ⟨x', m'⟩ _ hne
          exact Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => by
            by_cases hxx : x' = x
            · subst hxx
              have hmm : m' ≠ m := fun hm => hne (by subst hm; rfl)
              simp [Matrix.conjTranspose_apply, slotOp_apply, hmm]
            · simp [liftRun_apply, hxx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun h => hk1 h.2)]
        refine Finset.sum_eq_zero fun ⟨x', m'⟩ _ => Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
        have hne : Function.update κ' t none ≠ κ₁ :=
          fun heq => hk1 (by simpa using (congrFun heq t).symm)
        simp [Matrix.conjTranspose_apply, slotOp_apply, hne]
    · rw [if_neg (fun h => hm h.1)]
      refine Finset.sum_eq_zero fun ⟨x', m'⟩ _ => Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
      by_cases hmm : m' = m₁
      · subst hmm
        simp [liftRun_apply, Ne.symm hm]
      · simp [Matrix.conjTranspose_apply, slotOp_apply, hmm]
  -- Now finish using hcol and collapsing the second slotOp!
  by_cases hm : m₁ = m₂
  · subst hm
    by_cases hbl : κ₁ t = none ∧ κ₂ t = none
    · have hsum : ∑ x : Fin D, ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
          star (branchB2 S θ l₁ x y₁) *
            X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
              (r₂, Function.update κ₂ t (some (Sum.inr l₂))) *
            branchB2 S θ l₂ x y₂ = 0 := by
        have hkeep : ∀ l₁ l₂ : Lab2 k,
            ∑ x : Fin D, star (branchB2 S θ l₁ x y₁) *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                (r₂, Function.update κ₂ t (some (Sum.inr l₂))) *
              branchB2 S θ l₂ x y₂ =
            ((branchB2 S θ l₁)ᴴ * branchB2 S θ l₂) y₁ y₂ *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                (r₂, Function.update κ₂ t (some (Sum.inr l₂))) := by
          intro l₁ l₂
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by
            simp only [Matrix.conjTranspose_apply]; ring
        rw [Finset.sum_comm]
        have hswap2 : (∑ l₁ : Lab2 k, ∑ x : Fin D, ∑ l₂ : Lab2 k,
            star (branchB2 S θ l₁ x y₁) *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                (r₂, Function.update κ₂ t (some (Sum.inr l₂))) *
              branchB2 S θ l₂ x y₂) =
            ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
              ((branchB2 S θ l₁)ᴴ * branchB2 S θ l₂) y₁ y₂ *
                X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                  (r₂, Function.update κ₂ t (some (Sum.inr l₂))) :=
          Finset.sum_congr rfl fun l₁ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l₂ _ => hkeep l₁ l₂
        rw [hswap2]
        have hzero_pair : ∀ l₁ l₂ : Lab2 k,
            (¬ ∃ f u v u' v', l₁ = .ord f u v ∧ l₂ = .ord f u' v') →
            X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
              (r₂, Function.update κ₂ t (some (Sum.inr l₂))) = 0 := by
          intro l₁ l₂ hnot
          by_contra hx
          have hs := hsupp _ _ _ _ hx
          have hd := hdiag _ _ _ _ hx
          simp only [Function.update_self] at hs hd
          cases l₁ with
          | ord f u v =>
            cases l₂ with
            | ord f' u' v' =>
              have hff : f = f' := by
                simpa [LCOrdersAAux.ordBF] using hd
              subst hff
              exact hnot ⟨f, u, v, u', v', rfl, rfl⟩
            | mark _ _ _ => simp [LCOrdersAAux.ordBF] at hd
            | bot => simp [LCOrdersAAux.ordBF] at hd
            | unused => simp [LCOrdersAAux.ordBF] at hd
          | mark _ _ _ => simp [LCOrdersAAux.ordBF] at hs
          | bot => simp [LCOrdersAAux.ordBF] at hs
          | unused => simp [LCOrdersAAux.ordBF] at hs
        have hsum_ord : ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
            ((branchB2 S θ l₁)ᴴ * branchB2 S θ l₂) y₁ y₂ *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                (r₂, Function.update κ₂ t (some (Sum.inr l₂))) =
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              ((branchB2 S θ (.ord f u v))ᴴ * branchB2 S θ (.ord f u' v')) y₁ y₂ *
                X (r₁, Function.update κ₁ t (some (Sum.inr (.ord f u v))))
                  (r₂, Function.update κ₂ t (some (Sum.inr (.ord f u' v')))) := by
          rw [Lab2.sum_univ]
          simp_rw [Lab2.sum_univ]
          have hz1 : ∀ l₂, X (r₁, Function.update κ₁ t (some (Sum.inr .bot)))
              (r₂, Function.update κ₂ t (some (Sum.inr l₂))) = 0 := fun l₂ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, h, _⟩ => by cases h
          have hz2 : ∀ l₂, X (r₁, Function.update κ₁ t (some (Sum.inr .unused)))
              (r₂, Function.update κ₂ t (some (Sum.inr l₂))) = 0 := fun l₂ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, h, _⟩ => by cases h
          have hz3 : ∀ f u v l₂, X (r₁, Function.update κ₁ t (some (Sum.inr (.mark f u v))))
              (r₂, Function.update κ₂ t (some (Sum.inr l₂))) = 0 := fun _ _ _ _ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, h, _⟩ => by cases h
          have hz4 : ∀ f u v, X (r₁, Function.update κ₁ t (some (Sum.inr (.ord f u v))))
              (r₂, Function.update κ₂ t (some (Sum.inr .bot))) = 0 := fun _ _ _ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, _, h⟩ => by cases h
          have hz5 : ∀ f u v, X (r₁, Function.update κ₁ t (some (Sum.inr (.ord f u v))))
              (r₂, Function.update κ₂ t (some (Sum.inr .unused))) = 0 := fun _ _ _ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, _, h⟩ => by cases h
          have hz6 : ∀ f u v f' u' v', X (r₁, Function.update κ₁ t (some (Sum.inr (.ord f u v))))
              (r₂, Function.update κ₂ t (some (Sum.inr (.mark f' u' v')))) = 0 := fun _ _ _ _ _ _ =>
            hzero_pair _ _ fun ⟨_, _, _, _, _, _, h⟩ => by cases h
          have hzne : ∀ f f' u v u' v', f ≠ f' →
              X (r₁, Function.update κ₁ t (some (Sum.inr (.ord f u v))))
                (r₂, Function.update κ₂ t (some (Sum.inr (.ord f' u' v')))) = 0 :=
            fun _ _ _ _ _ _ hne =>
              hzero_pair _ _ fun ⟨_, _, _, _, _, h1, h2⟩ => by
                cases h1; cases h2; exact hne rfl
          simp only [hz1, hz2, hz3, hz4, hz5, hz6, mul_zero, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single f]
          · intro f' _ hf'
            exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
              simp [hzne f f' u v u' v' hf'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_ord, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun u' _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun v' _ => ?_
        have hG := congrFun (congrFun (branchB2_gram_flip S θ 0 u v u' v') y₁) y₂
        simp only [zero_add] at hG
        have hXodd := hodd r₁ r₂
          (Function.update κ₁ t (some (Sum.inr (.ord 0 u v))))
          (Function.update κ₂ t (some (Sum.inr (.ord 0 u' v'))))
        simp only [flipSlot, Function.update_idem, Function.update_self, flipOpt, flipLab2,
          zero_add] at hXodd
        rw [hG, hXodd]
        ring
      have hLHS : ∑ x : Fin D, ∑ m : P.Mem, ∑ r : Ref k, ∑ κ : Env2 P.L k,
          ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P X)
              ((y₁, m₁), r₁, κ₁) ((x, m), r, κ) *
            slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t ((x, m), r, κ)
              ((y₂, m₁), r₂, κ₂) =
          ∑ x : Fin D, ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
            star (branchB2 S θ l₁ x y₁) *
              X (r₁, Function.update κ₁ t (some (Sum.inr l₁)))
                (r₂, Function.update κ₂ t (some (Sum.inr l₂))) *
              branchB2 S θ l₂ x y₂ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₂]
          · have hsum_opt : ∀ f : Env2 P.L k → ℂ,
                (∀ κ, Function.update κ t none ≠ κ₂ → f κ = 0) →
                ∑ κ, f κ = ∑ w : Option (Lab2 k ⊕ Lab2 k), f (Function.update κ₂ t w) := by
              intro f hf
              have hinj : Function.Injective (Function.update κ₂ t) := fun w₁ w₂ h => by
                simpa using congrFun h t
              refine (Fintype.sum_of_injective _ hinj _ _ (fun κ hκ => hf κ fun heq =>
                hκ ⟨κ t, by
                  funext j
                  by_cases hj : j = t
                  · subst hj; simp
                  · simpa [Function.update_of_ne hj] using (congrFun heq j).symm⟩)
                (fun _ => rfl)).symm
            rw [hsum_opt _ fun κ hne => by simp [slotOp_apply, hne]]
            have hu2 : Function.update κ₂ t none = κ₂ := by rw [← hbl.2, Function.update_eq_self]
            simp only [Fintype.sum_option, Fintype.sum_sum_type, hcol, hbl.1, and_self, ↓reduceIte,
              slotOp_apply, Function.update_idem, Function.update_self, hu2,
              Option.elim_none, mul_zero, Option.elim_some,
              TC.Protocol.slotKraus, ht, krausOf_boxB2,
              TC.Protocol.boxKraus, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply,
              mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_mul]
            exact Finset.sum_comm
          · intro r _ hr
            exact Finset.sum_eq_zero fun κ _ => by simp [slotOp_apply, hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m _ hm
          exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun κ _ => by
            simp [slotOp_apply, hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Align the nested sum shape on the LHS and apply hsum.
      have hLHS' : (∑ i : Fin D × P.Mem, ∑ j : Ref k × Env2 P.L k,
          ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P X)
              ((y₁, m₁), r₁, κ₁) (i, j) *
            slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t (i, j) ((y₂, m₁), r₂, κ₂)) =
          ∑ x : Fin D, ∑ m : P.Mem, ∑ r : Ref k, ∑ κ : Env2 P.L k,
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P X)
                ((y₁, m₁), r₁, κ₁) ((x, m), r, κ) *
              slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t ((x, m), r, κ)
                ((y₂, m₁), r₂, κ₂) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ =>
          Fintype.sum_prod_type _
      rw [hLHS', hLHS, hsum]
    · refine Finset.sum_eq_zero fun ⟨x, m⟩ _ => Finset.sum_eq_zero fun ⟨r, κ⟩ _ => ?_
      by_cases h1 : κ₁ t = none
      · have h2 : κ₂ t ≠ none := fun h2 => hbl ⟨h1, h2⟩
        have hne : Function.update κ t none ≠ κ₂ := fun heq => h2 (by simpa using (congrFun heq t).symm)
        simp [slotOp_apply, hne]
      · rw [hcol, if_neg (fun h => h1 h.2), zero_mul]
  · refine Finset.sum_eq_zero fun ⟨x, m⟩ _ => Finset.sum_eq_zero fun ⟨r, κ⟩ _ => ?_
    rw [hcol]
    by_cases h1 : m = m₁
    · subst h1; simp [slotOp_apply, hm]
    · simp [h1]

end LCOrdersAux

/-- **C45 (FL-23)**: each `U`-variation slot coefficient `B^U_{H t}` is centered at slot `t`,
by coin averaging (`W.coin_average t`) and the fair sign `y_t` of box `B`. -/
theorem BU_centered (H : PIdx k) (t : Fin P.L) (θ : Theta2 k) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t (W.BU H t) := by
  unfold WeightData.BU
  split_ifs with hpt
  · let Y : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k) := fun r =>
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))
    have hfactor : W.compressRefEnv (fun r =>
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
              envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))) =
        (2 : ℂ)⁻¹ • W.compressRefEnv (fun r =>
          (2 : ℂ) • (envToRefEnv (W.oEnv t r) * Y r * envToRefEnv (W.oEnv t r))) := by
      rw [show (2 : ℂ)⁻¹ • W.compressRefEnv _ =
          W.compressRefEnv (fun r => (2 : ℂ)⁻¹ • ((2 : ℂ) •
            (envToRefEnv (W.oEnv t r) * Y r * envToRefEnv (W.oEnv t r)))) by
        simp only [WeightData.compressRefEnv, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]]
      congr 1; funext r
      rw [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
      simp only [Y, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      have hne : s ≠ t := fun h => by subst h; omega
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      have ho_sq : W.oEnv t r = W.oEnv t r * W.oEnv t r := by
        unfold WeightData.oEnv; split_ifs
        · rw [wtOrdProjEnv, ← wtEnvReg_mul, wtOrdProjReg_mul_self]
        · simp
      have hc1 : W.oEnv s r * W.oEnv t r = W.oEnv t r * W.oEnv s r :=
        (LCOrdersAAux.oEnv_comm_oEnv W s t r).eq
      have hc2 : Commute (envToRefEnv (W.oEnv t r)) (envToRefEnv (wtOrdSignEnv s)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, (LCOrdersAAux.oEnv_comm_wtOrdSignEnv W t s r).eq]
      have hc3 : Commute (envToRefEnv (W.oEnv t r)) (envToRefEnv (wtOrdSignEnv t)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, (LCOrdersAAux.oEnv_comm_wtOrdSignEnv W t t r).eq]
      have hc4 : Commute (envToRefEnv (W.oEnv t r)) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (oEnv_comm_uSupp W t r (W.Ui_uSupp s r _)).eq]
      have hc5 : Commute (envToRefEnv (W.oEnv t r)) (W.Jref t r) := by
        rw [W.Jref_expand]
        refine (Commute.sum_right _ _ _ fun H' _ => ?_).smul_right _
        refine (wtRefEnvRegs_op1_ref_comm_envToRefEnv (pauli H') _).symm.mul_right ?_
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul, (oEnv_comm_uSupp W t r (W.Ui_uSupp t r _)).eq]
      have hc6 : Commute (envToRefEnv (W.oEnv t r)) (envToRefEnv (W.Est s t r)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul]
        congr 1; rw [W.E_expand hne]
        refine (Commute.sum_right _ _ _ fun L' _ => ?_).smul_right _
        exact (LCOrdersAAux.oEnv_comm_op1_slotOut W t s r _).mul_right
          (LCOrdersAAux.oEnv_comm_op1_slotOut W t t r _)
      have hcommR : Commute (envToRefEnv (W.oEnv t r))
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)) := by
        have hc0 : Commute (envToRefEnv (W.oEnv t r)) (envToRefEnv (W.oEnv s r)) := by
          show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
          rw [← envToRefEnv_mul, ← envToRefEnv_mul, (LCOrdersAAux.oEnv_comm_oEnv W t s r).eq]
        have hD : Commute (envToRefEnv (W.oEnv t r))
            (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t)) := by
          simp only [envToRefEnv_mul]; exact (hc0.mul_right hc2).mul_right hc3
        exact ((hD.mul_right hc4).mul_right hc5).mul_right hc6
      conv_lhs => rw [hc1]; rw [ho_sq]
      have hLHS_eq :
          envToRefEnv ((W.oEnv t r * W.oEnv t r) * W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
            envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r) =
          envToRefEnv (W.oEnv t r) *
            (envToRefEnv (W.oEnv t r) *
              (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
                envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r))) := by
        simp only [envToRefEnv_mul, Matrix.mul_assoc]
      have hRHS_eq :
          envToRefEnv (W.oEnv t r) *
            (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
              envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)) *
            envToRefEnv (W.oEnv t r) =
          envToRefEnv (W.oEnv t r) *
            ((envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t) *
              envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)) *
              envToRefEnv (W.oEnv t r)) := Matrix.mul_assoc _ _ _
      rw [hLHS_eq, hRHS_eq, hcommR.eq]
    rw [hfactor, W.coin_average t Y]
    let slotsLT : Finset (Fin P.L) := Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t
    have hsub : slotsLT ⊆ Finset.univ.erase t := fun j hj => by
      have hlt : (j : ℕ) < t := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ _⟩
    rw [W.compressRefEnvSet_eq_of_subset hsub
      (fun r => envToRefEnv (wtOrdProjEnv t) * Y r * envToRefEnv (wtOrdProjEnv t))]
    · refine LCOrdersAux.centeredTest_of_flipOdd_ord hpt θ _ ?_ ?_ ?_
      · refine LCOrdersAux.FlipOdd.smul (LCOrdersAux.FlipOdd.sum _ fun r _ => ?_) _
        have hs := (LCOrdersAux.flipInv_envToRefEnv_sampEnvSet W
          (show t ∉ slotsLT by simp [slotsLT]) r).1
        have hp := (LCOrdersAux.flipInv_wtOrdProjEnv_t (L := P.L) (k := k) t).1
        refine (hs.conjTranspose.mul_odd (hp.mul_odd ?_ |>.mul_inv hp)).mul_inv hs
        refine LCOrdersAux.FlipOdd.sum _ fun s hs' => ?_
        have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs').2.2
        have hne : s ≠ t := fun h => by subst h; omega
        refine LCOrdersAux.FlipOdd.smul (LCOrdersAux.FlipOdd.smul ?_ _) _
        have ho_s : LCOrdersAux.FlipInv t (envToRefEnv (W.oEnv s r)) := by
          unfold WeightData.oEnv; split_ifs
          · exact (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne _).1
          · rw [envToRefEnv_zero]; exact LCOrdersAux.FlipInv.zero t
        have hsg_s := (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne (wtOrdSignReg k)).1
        have hsg_t := (LCOrdersAux.flipOdd_wtOrdSignEnv_t (L := P.L) (k := k) t).1
        have hUi := (LCOrdersAux.flipInv_envToRefEnv_uSupp_clean t (W.Ui_uSupp s r (pauli H)ᵀ)).1
        have hJr : LCOrdersAux.FlipInv t (W.Jref t r) := by
          rw [W.Jref_expand]
          refine LCOrdersAux.FlipInv.smul (LCOrdersAux.FlipInv.sum _ fun H' _ => ?_) _
          have href : LCOrdersAux.FlipInv t ((wtRefEnvRegs P.L k).op1 .ref (pauli H')) := by
            intro r₁ r₂ κ₁ κ₂
            rw [LCOrdersAAux.wtRefEnvRegs_op1_ref_eq]
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply,
              (LCOrdersAux.flipSlot_involutive t).injective.eq_iff]
          exact href.mul (LCOrdersAux.flipInv_envToRefEnv_uSupp_clean t (W.Ui_uSupp t r _)).1
        have hEs : LCOrdersAux.FlipInv t (envToRefEnv (W.Est s t r)) := by
          rw [W.E_expand hne, envToRefEnv_smul, envToRefEnv_sum]
          refine LCOrdersAux.FlipInv.smul (LCOrdersAux.FlipInv.sum _ fun L' _ => ?_) _
          rw [WeightData.Ds, envToRefEnv_mul, LCOrdersAux.wtEnvRegs_op1_slotOut_eq_wtEnvReg]
          exact (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne _).1.mul
            (LCOrdersAux.flipInv_envToRefEnv_op1_slotOut t _).1
        simp only [envToRefEnv_mul]
        exact (((((ho_s.mul hsg_s).mul_odd hsg_t).mul_inv hUi).mul_inv hJr).mul_inv hEs)
      · refine LCOrdersAux.OrdBFDiag.smul (LCOrdersAux.OrdBFDiag.sum _ fun r _ => ?_) _
        have hs := (LCOrdersAux.flipInv_envToRefEnv_sampEnvSet W
          (show t ∉ slotsLT by simp [slotsLT]) r).2
        have hp := (LCOrdersAux.flipInv_wtOrdProjEnv_t (L := P.L) (k := k) t).2
        refine (hs.conjTranspose.mul ((hp.mul ?_).mul hp)).mul hs
        refine LCOrdersAux.OrdBFDiag.sum _ fun s hs' => ?_
        have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs').2.2
        have hne : s ≠ t := fun h => by subst h; omega
        refine LCOrdersAux.OrdBFDiag.smul (LCOrdersAux.OrdBFDiag.smul ?_ _) _
        have ho_s : LCOrdersAux.OrdBFDiag t (envToRefEnv (W.oEnv s r)) := by
          unfold WeightData.oEnv; split_ifs
          · exact (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne _).2
          · rw [envToRefEnv_zero]; exact LCOrdersAux.OrdBFDiag.zero t
        have hsg_s := (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne (wtOrdSignReg k)).2
        have hsg_t := (LCOrdersAux.flipOdd_wtOrdSignEnv_t (L := P.L) (k := k) t).2
        have hUi := (LCOrdersAux.flipInv_envToRefEnv_uSupp_clean t (W.Ui_uSupp s r (pauli H)ᵀ)).2
        have hJr : LCOrdersAux.OrdBFDiag t (W.Jref t r) := by
          rw [W.Jref_expand]
          refine LCOrdersAux.OrdBFDiag.smul (LCOrdersAux.OrdBFDiag.sum _ fun H' _ => ?_) _
          have href : LCOrdersAux.OrdBFDiag t ((wtRefEnvRegs P.L k).op1 .ref (pauli H')) := by
            intro r₁ r₂ κ₁ κ₂ h
            rw [LCOrdersAAux.wtRefEnvRegs_op1_ref_eq] at h
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at h
            have heq : κ₁ = κ₂ := by
              by_contra hc; simp [hc] at h
            rw [heq]
          exact href.mul (LCOrdersAux.flipInv_envToRefEnv_uSupp_clean t (W.Ui_uSupp t r _)).2
        have hEs : LCOrdersAux.OrdBFDiag t (envToRefEnv (W.Est s t r)) := by
          rw [W.E_expand hne, envToRefEnv_smul, envToRefEnv_sum]
          refine LCOrdersAux.OrdBFDiag.smul (LCOrdersAux.OrdBFDiag.sum _ fun L' _ => ?_) _
          rw [WeightData.Ds, envToRefEnv_mul, LCOrdersAux.wtEnvRegs_op1_slotOut_eq_wtEnvReg]
          exact (LCOrdersAux.flipInv_envToRefEnv_wtEnvReg_ne hne _).2.mul
            (LCOrdersAux.flipInv_envToRefEnv_op1_slotOut t _).2
        simp only [envToRefEnv_mul]
        exact ((((ho_s.mul hsg_s).mul hsg_t).mul hUi).mul hJr).mul hEs
      · intro r₁ r₂ κ₁ κ₂ h
        have hsm := right_ne_zero_of_mul h
        unfold WeightData.compressRefEnvSet at hsm
        rw [Matrix.sum_apply] at hsm
        obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsm
        rw [Matrix.mul_apply] at hr
        obtain ⟨⟨ra, κa⟩, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
        have hL := left_ne_zero_of_mul h1
        rw [Matrix.mul_apply] at hL
        obtain ⟨⟨rb, κb⟩, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
        have hs := left_ne_zero_of_mul h2
        have hmid := right_ne_zero_of_mul h2
        dsimp only at hmid
        rw [Matrix.mul_apply] at hmid
        obtain ⟨⟨rc, κc⟩, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmid
        have hmidL := left_ne_zero_of_mul h3
        rw [Matrix.mul_apply] at hmidL
        obtain ⟨⟨rd, κd⟩, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmidL
        have hp := left_ne_zero_of_mul h4
        have hkt : κ₁ t = κb t := by
          have hse : W.sampEnvSet slotsLT r κb κ₁ ≠ 0 := by
            simp only [Matrix.conjTranspose_apply, envToRefEnv, Matrix.kroneckerMap_apply] at hs
            exact (mul_ne_zero_iff.mp (star_ne_zero.mp hs)).2
          simp only [WeightData.sampEnvSet, Matrix.of_apply] at hse
          have hf := Finset.prod_ne_zero_iff.mp hse t (Finset.mem_univ t)
          have htnot : t ∉ slotsLT := by simp [slotsLT]
          simp only [htnot, ↓reduceIte, Matrix.one_apply] at hf
          by_contra hc; simp [Ne.symm hc] at hf
        rw [hkt]
        simp only [envToRefEnv, Matrix.kroneckerMap_apply, LCOrdersAAux.wtOrdProjEnv_eq_diagonal,
          Matrix.diagonal_apply] at hp
        have hne0 := right_ne_zero_of_mul hp
        split_ifs at hne0 with h1 h2
        · exact h2
        · exact absurd rfl hne0
        · exact absurd rfl hne0
    · intro r r' hlt _
      have hr : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j := fun j hj =>
        hlt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      have hY : Y r = Y r' :=
        Finset.sum_congr rfl fun s hs => by
          have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
          obtain ⟨h1, h2, h3, h4⟩ := LCOrdersAux.BU_summand_congr W hst hr
          rw [h1, h2, h3, h4]
      exact congrArg (fun M => envToRefEnv (wtOrdProjEnv t) * M * envToRefEnv (wtOrdProjEnv t)) hY
    · intro r j hjJ hjnot M
      have hne : j ≠ t := (Finset.mem_erase.mp hjJ).1
      have htj : (t : ℕ) < j := by
        by_contra hle; push Not at hle
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))⟩)
      have hc_p : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (wtOrdProjEnv t)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [wtOrdProjEnv, ← envToRefEnv_mul, ← envToRefEnv_mul,
          (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).eq]
      refine (hc_p.mul_right ?_).mul_right hc_p
      refine Commute.sum_right _ _ _ fun s hs => ?_
      have hst : (s : ℕ) < t := (Finset.mem_filter.mp hs).2.2
      refine Commute.smul_right (Commute.smul_right ?_ _) _
      have hc_o : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.oEnv s r)) := by
        unfold WeightData.oEnv; split_ifs
        · show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
          rw [wtOrdProjEnv, ← envToRefEnv_mul, ← envToRefEnv_mul,
            (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).eq]
        · rw [envToRefEnv_zero]; exact Commute.zero_right _
      have hc_sg : ∀ i : Fin P.L, (i : ℕ) ≤ t →
          Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (wtOrdSignEnv i)) := by
        intro i hi
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [wtOrdSignEnv, ← envToRefEnv_mul, ← envToRefEnv_mul,
          (wtEnvReg_commute_of_ne (fun h => by subst h; omega) M _).eq]
      have hc_D : Commute (envToRefEnv (wtEnvReg j M))
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s * wtOrdSignEnv t)) := by
        simp only [envToRefEnv_mul]
        exact (hc_o.mul_right (hc_sg s hst.le)).mul_right (hc_sg t le_rfl)
      have hc_U : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.Ui s r (pauli H)ᵀ)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        have hm : boxMask P s j = false := by simp [boxMask]; omega
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (LCOrdersAux.uSupp_comm_wtEnvReg hm M (W.Ui_uSupp s r _)).eq]
      have hc_J : Commute (envToRefEnv (wtEnvReg j M)) (W.Jref t r) :=
        LCOrdersAux.comm_wtEnvReg_Jref_of_gt W htj r M
      have hc_E : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (W.Est s t r)) := by
        show envToRefEnv _ * envToRefEnv _ = envToRefEnv _ * envToRefEnv _
        rw [← envToRefEnv_mul, ← envToRefEnv_mul,
          (LCOrdersAux.comm_wtEnvReg_Est_of_gt W hst htj r M).eq]
      exact ((hc_D.mul_right hc_U).mul_right hc_J).mul_right hc_E
  · simp [CenteredTest, liftRun]

end BUProps

/-! ### `U_backward_data`, `U_centeredTestInstance`, and C45 (`a_second_bound`) -/

section UBackward

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)

/-- **C45 (`U_backward_data`)**: complete `LC.BackwardData` for the `U`-variation in order
`second` (`π = true`) on the zero-bias regime-2 family `fam2 S p 0 0 0`, with slot coefficients
`B^U_{H t}` (`W.BU H t`). -/
def U_backward_data (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    BackwardData S P true (fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩)
      {H : PIdx k // H ≠ 0} where
  flow H := uFlow2 H.1
  flow_mp H z := uFlow2_mp H.1 z
  flow_zero H := uFlow2_zero H.1
  flow_add H z t := uFlow2_add H.1 z t
  continuous_flow H := continuous_uFlow2 H.1
  dVA H := dVA_u S p H.1
  dVB _ _ := 0
  hasDerivAt_VA H θ x y := by
    have h := hasDerivAt_boxA2_uFlow2 S p 0 0 0 H.1 θ 0 x y
    simpa [uFlow2_zero, dVA_u] using h
  hasDerivAt_VB H θ x y := by
    simpa [boxB2_uFlow2] using hasDerivAt_const (0 : ℝ) (boxB2 S θ x y)
  continuous_dVA H := continuous_dVA_u S p H.1
  continuous_dVB _ := continuous_const
  deriv_retOnly H i θ hi := by
    have hpat : P.pattern i = true := by
      cases hp : P.pattern i <;> simp [hp] at hi ⊢
    exact slotOp_eq_zero_of_true P (dVA_u S p H.1 θ) hpat
  deriv_centered H i θ hi := dVA_u_centered S p P H.1 hi θ
  corr := alignCorr S true
  corr_unitary θ := alignCorr_mem_unitaryGroup S true θ
  continuous_corr := continuous_alignCorr S true
  corr_outOnly θ := ⟨alignCorrOut S true θ, rfl⟩
  gen H := alignGen S true H.1
  gen_isHermitian H := alignGen_isHermitian S true H.1
  gen_comm_Zh H := alignGen_mul_alignZh S true H.1
  gen_outOnly H := ⟨_, rfl⟩
  hasDerivAt_corr H θ i j := hasDerivAt_alignCorr_uFlow2 S H.1 θ i j
  ideal_parity θ := ideal_parity_trace S p 0 0 0 θ hp ⟨by norm_num, by norm_num⟩ true
  coeff H t _ := W.BU H.1 t
  herm H t _ := BU_isHermitian W H.1 t
  suppLE H t _ := BU_suppLE W H.1 t
  centered H t θ := BU_centered W H.1 t θ
  outOnly H t _ ht := by
    simp only [retBox_true] at ht
    simp only [WeightData.BU, ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  invariant _ _ _ _ := rfl
  continuous_coeff _ _ := continuous_const
  comm_refZ H t _ := (BU_indepH' W H.1 t).comm_refEnvZh' P
  comm_refX H t _ := (BU_indepH' W H.1 t).comm_refEnvXh' P

/-- **Regime-2 `CenteredTestInstance`** (order `second`, `U`-variation): bundled for
`TCRegimeHigh.regime2_instance` and `LCLemma4`. -/
def U_centeredTestInstance (hp : p ∈ Set.Icc (0 : ℝ) 1) : TC.CenteredTestInstance S P where
  π := true
  fam := fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩
  𝒜 := {H : PIdx k // H ≠ 0}
  back := U_backward_data W hp

section UIdentities

variable (hp : p ∈ Set.Icc (0 : ℝ) 1)

@[simp] theorem U_backward_data_v (θ : Theta2 k) :
    (U_backward_data W hp).v θ = W.vSecond θ :=
  rfl

@[simp] theorem U_backward_data_w (θ : Theta2 k) :
    (U_backward_data W hp).w θ = W.wSecond θ :=
  rfl

/-- The weighted derivative `𝒟 v_second` of `U_backward_data` equals `W.DU`. -/
theorem U_Dv_eq (θ : Theta2 k) : (U_backward_data W hp).Dv θ = W.DU θ := by
  show ∑ H : {H : PIdx k // H ≠ 0}, lift P (W.BUsum H.1) *ᵥ W.dvU H.1 θ =
    ∑ H ∈ Finset.univ.erase (0 : PIdx k), lift P (W.BUsum H) *ᵥ W.dvU H θ
  exact (Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
    (fun H => by simp [Finset.mem_erase])
    (fun H => lift P (W.BUsum H) *ᵥ W.dvU H θ)).symm

/-- The output test `M` of `U_backward_data` reconstructs `W.Msecond` (by `W.Jout_expand` and
`outRefOp_alignGen_eq`). -/
theorem U_Mtest_eq (θ : Theta2 k) : (U_backward_data W hp).Mtest θ = W.Msecond := by
  change ∑ H : {H : PIdx k // H ≠ 0},
      outRefOp P (Lab2 k) (Lab2 k) (alignGen S true H.1) * lift P (W.BUsum H.1) = W.Msecond
  rw [(Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
    (fun H => by simp [Finset.mem_erase])
    (fun H => outRefOp P (Lab2 k) (Lab2 k) (alignGen S true H) * lift P (W.BUsum H))).symm]
  simp_rw [outRefOp_alignGen_eq P S true, show orderCtrl true = (1 : Fin 2) from rfl,
    Matrix.mul_assoc]
  rw [← Finset.mul_sum]
  unfold WeightData.Msecond
  congr 1
  have hpush : ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BUsum H) =
      W.compressOut fun r =>
        ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          ∑ t ∈ slotsB P,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
              (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
                ((wtOutRegs P S).op1 .out (pauli H) *
                  lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
                    envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r *
                    envToRefEnv (W.Est s t r)))) := by
    have hterm : ∀ H : PIdx k,
        (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BUsum H) =
          W.compressOut fun r =>
            ∑ t ∈ slotsB P,
              ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
                (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
                  ((wtOutRegs P S).op1 .out (pauli H) *
                    lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
                      envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r *
                      envToRefEnv (W.Est s t r)))) := by
      intro H
      have hBU : W.BUsum H = W.compressRefEnv fun r =>
          ∑ t ∈ slotsB P,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
              (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
                (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
                  envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r))) := by
        simp only [WeightData.BUsum, WeightData.BU, WeightData.compressRefEnv, slotsB,
          Finset.sum_filter]
        trans ∑ t : Fin P.L, ∑ r : Fin P.L → W.Sm,
            if P.pattern t = true then
              (W.sampRefEnv r)ᴴ *
                (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
                  (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
                    (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
                      envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))) *
                W.sampRefEnv r
            else 0
        · exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp [Finset.sum_filter]
      rw [hBU, ← W.compressOut_lift, WeightData.compressOut, WeightData.compressOut, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [WeightData.sampOut, lift_conjTranspose]
      have hcomm_r : ∀ M : CMatrix (RefEnv2 P.L k),
          (wtOutRegs P S).op1 .out (pauli H) *
            (lift P (W.sampRefEnv r)ᴴ * lift P M * lift P (W.sampRefEnv r)) =
          lift P (W.sampRefEnv r)ᴴ *
            ((wtOutRegs P S).op1 .out (pauli H) * lift P M) *
            lift P (W.sampRefEnv r) := fun M => by
        calc _ = (wtOutRegs P S).op1 .out (pauli H) * lift P (W.sampRefEnv r)ᴴ *
                lift P M * lift P (W.sampRefEnv r) := by simp only [Matrix.mul_assoc]
          _ = lift P (W.sampRefEnv r)ᴴ * (wtOutRegs P S).op1 .out (pauli H) *
                lift P M * lift P (W.sampRefEnv r) := by
              rw [(wtOutRegs_op1_out_comm_lift P S (pauli H) (W.sampRefEnv r)ᴴ).eq]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hcomm_r]
      refine congrArg (fun M => lift P (W.sampRefEnv r)ᴴ * M * lift P (W.sampRefEnv r)) ?_
      rw [LCOrdersAAux.lift_sum_aux, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [LCOrdersAAux.lift_sum_aux, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [lift_smul, Matrix.mul_smul]
    simp_rw [hterm, WeightData.compressOut]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [hpush]
  congr 1; funext r
  rw [Finset.sum_comm]
  have hswap : ∀ t ∈ slotsB P,
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            ((wtOutRegs P S).op1 .out (pauli H) *
              lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
                envToRefEnv (W.Ui s r (pauli H)ᵀ) * W.Jref t r * envToRefEnv (W.Est s t r)))) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
          W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))) := by
    intro t _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [W.Jout_expand, Matrix.mul_smul, Matrix.smul_mul, smul_comm (4 : ℂ) ((4 ^ k : ℂ)⁻¹),
      Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    congr 1; congr 1
    simp only [lift_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((wtOutRegs P S).op1 .out (pauli H)),
      (wtOutRegs_op1_out_comm_lift P S (pauli H) _).eq, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hswap]
  have hdb : ∀ (s t : Fin P.L),
      (t ∈ slotsB P ∧ P.pattern s = false ∧ (s : ℕ) < t) ↔
      (s ∈ slotsA P ∧ P.pattern t = true ∧ (s : ℕ) < t) := by
    intro s t; simp only [slotsA, slotsB, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  calc ∑ t ∈ slotsB P,
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
              W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r)))
      = ∑ t ∈ slotsB P, ∑ s ∈ Finset.univ,
          if P.pattern s = false ∧ (s : ℕ) < t then
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
              W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))) else 0 :=
        Finset.sum_congr rfl fun t _ => by rw [Finset.sum_filter]
    _ = ∑ t ∈ Finset.univ, ∑ s ∈ Finset.univ,
          if P.pattern t = true ∧ P.pattern s = false ∧ (s : ℕ) < t then
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
              W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))) else 0 := by
        rw [slotsB, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hpt : P.pattern t = true <;> simp [hpt]
    _ = ∑ s ∈ Finset.univ, ∑ t ∈ Finset.univ,
          if P.pattern s = false ∧ P.pattern t = true ∧ (s : ℕ) < t then
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
              W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
          by_cases hps : P.pattern s = false <;> by_cases hpt : P.pattern t = true <;>
            simp [hps, hpt]
    _ = ∑ s ∈ slotsA P,
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)) *
              W.Jout s r * lift P (W.Jref t r * envToRefEnv (W.Est s t r))) := by
        rw [slotsA, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_filter]
        by_cases hps : P.pattern s = false <;> simp [hps]

@[simp] theorem U_centeredTestInstance_π : (U_centeredTestInstance W hp).π = true :=
  rfl

/-- The signed mean of `U_centeredTestInstance` equals `W.aSecond`. -/
theorem U_centeredTestInstance_mean : (U_centeredTestInstance W hp).mean = W.aSecond := by
  unfold TC.CenteredTestInstance.mean U_centeredTestInstance WeightData.aSecond
  simp only [U_backward_data_w W hp, U_Mtest_eq W hp]
  rfl

/-- The output-test `L²` norm of `U_centeredTestInstance` equals `‖M_second w_second‖₂`. -/
theorem U_centeredTestInstance_normM :
    (U_centeredTestInstance W hp).normM = L2 (haar2 k) (fun θ => W.Msecond *ᵥ W.wSecond θ) := by
  unfold TC.CenteredTestInstance.normM U_centeredTestInstance
  simp only [U_backward_data_w W hp, U_Mtest_eq W hp]
  rfl

/-- The derivative `L²` norm of `U_centeredTestInstance` equals `‖𝒟_U v_second‖₂`. -/
theorem U_centeredTestInstance_normD :
    (U_centeredTestInstance W hp).normD = L2 (haar2 k) W.DU := by
  unfold TC.CenteredTestInstance.normD U_centeredTestInstance
  have h : (U_backward_data W hp).Dv = W.DU := funext (U_Dv_eq W hp)
  rw [h]
  rfl

/-- `normD + normM` of `U_centeredTestInstance` equals `W.normSecond` (for
`TCRegimeHigh.regime2_instance`). -/
theorem U_centeredTestInstance_normD_add_normM :
    (U_centeredTestInstance W hp).normD + (U_centeredTestInstance W hp).normM = W.normSecond := by
  rw [U_centeredTestInstance_normD W hp, U_centeredTestInstance_normM W hp,
    WeightData.normSecond, add_comm]

end UIdentities

/-- **C45 (norm form)**: `|W.aSecond| ≤ 2 √ε · W.normSecond`. -/
theorem a_second_bound_norm [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aSecond| ≤ 2 * Real.sqrt ε * W.normSecond := by
  have h := (U_centeredTestInstance W hp).abs_mean_le hP
  rwa [U_centeredTestInstance_mean W hp, U_centeredTestInstance_normD_add_normM W hp] at h

/-- **C45 (`a_second_bound`, plan's name)**: if `W.normSecond ≤ B`, then `|W.aSecond| ≤ 2 B √ε`
(covers both the two-list scale `B = C · b √β` and the equal-budget scale `B = C · b^{3/2}`). -/
theorem a_second_bound [NeZero D] {ε B : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hS : W.normSecond ≤ B) : |W.aSecond| ≤ 2 * B * Real.sqrt ε := by
  calc |W.aSecond| ≤ 2 * Real.sqrt ε * W.normSecond := a_second_bound_norm W hP hp
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * B * Real.sqrt ε := by ring

/-- **C45 (two-list form, master plan 5.3)**: for `HP : TC.HighParams cs k` and
`W : WeightData S HP.p P`, if `W.normSecond ≤ C (HP.b √HP.β)`, then
`|W.aSecond| ≤ 2 C (HP.b √HP.β) √ε`. -/
theorem a_second_bound_twoList [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : P.ErrLE ε)
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aSecond| ≤ 2 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using a_second_bound W hP (highP_mem_Icc HP) hS

/-! ### C48 (`eq:rotation`, LApp `[H33]`): combining order `first` and order `second` -/

/-- **C48 (`eq:rotation`, LApp `[H33]`, general `κ ≥ 0`)**: combining
`|W.aFirst - κ * W.ET.re| ≤ 2 B √ε` (from `LCTableG`) with `transfer_orders_le` and
`a_second_bound` yields `κ * |W.ET.re| ≤ 8 B √ε`. -/
theorem mul_abs_ET_re_le [NeZero D] {ε B κ : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 ≤ κ) (hFirst : |W.aFirst - κ * W.ET.re| ≤ 2 * B * Real.sqrt ε)
    (hNF : W.normFirst ≤ B) (hNS : W.normSecond ≤ B) :
    κ * |W.ET.re| ≤ 8 * B * Real.sqrt ε := by
  have h1 : |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε :=
    transfer_orders_le W hP hp hNF hNS
  have h2 : |W.aSecond| ≤ 2 * B * Real.sqrt ε := a_second_bound W hP hp hNS
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have h1p1 : 1 - p ≤ 1 := by linarith [hp.1]
  have h2' : |(1 - p) * W.aSecond| ≤ 2 * B * Real.sqrt ε := by
    rw [abs_mul, abs_of_nonneg h1p0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1p1).trans h2
  have heq : κ * W.ET.re =
      -(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond) + (1 - p) * W.aSecond := by
    ring
  calc κ * |W.ET.re| = |κ * W.ET.re| := by rw [abs_mul, abs_of_nonneg hκ]
    _ = |-(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond) + (1 - p) * W.aSecond| :=
        congrArg abs heq
    _ ≤ |-(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond)| +
          |(1 - p) * W.aSecond| := abs_add_le _ _
    _ ≤ |-(W.aFirst - κ * W.ET.re)| + |W.aFirst - (1 - p) * W.aSecond| +
          |(1 - p) * W.aSecond| := add_le_add (abs_add_le _ _) le_rfl
    _ = |W.aFirst - κ * W.ET.re| + |W.aFirst - (1 - p) * W.aSecond| +
          |(1 - p) * W.aSecond| := by rw [abs_neg]
    _ ≤ 2 * B * Real.sqrt ε + 4 * B * Real.sqrt ε + 2 * B * Real.sqrt ε :=
        add_le_add (add_le_add hFirst h1) h2'
    _ = 8 * B * Real.sqrt ε := by ring

/-- **C48 (`eq:rotation`, LApp `[H33]`)**: for `3/4 ≤ κ` (in particular `κ = 1 - 1/4^k` with
`k ≥ 1`), `|W.ET.re| ≤ (32 / 3) B √ε`. -/
theorem eq_rotation_of_a_first [NeZero D] {ε B κ : ℝ} (hP : P.ErrLE ε)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hκ : (3 : ℝ) / 4 ≤ κ)
    (hFirst : |W.aFirst - κ * W.ET.re| ≤ 2 * B * Real.sqrt ε)
    (hNF : W.normFirst ≤ B) (hNS : W.normSecond ≤ B) :
    |W.ET.re| ≤ (32 / 3) * B * Real.sqrt ε := by
  have h := mul_abs_ET_re_le W hP hp (by linarith) hFirst hNF hNS
  have h34 : (3 : ℝ) / 4 * |W.ET.re| ≤ κ * |W.ET.re| :=
    mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
  linarith

/-- **C45 (norm form, family-local)**: `|W.aSecond| ≤ 2 √ε · W.normSecond` from
`TC.ErrLEOnFam2Zero P S p ε`. -/
theorem a_second_bound_norm_of_error [NeZero D] {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aSecond| ≤ 2 * Real.sqrt ε * W.normSecond := by
  have h := (U_centeredTestInstance W hp).abs_mean_le_of_error (hP.fam2_errOn hp)
  rwa [U_centeredTestInstance_mean W hp, U_centeredTestInstance_normD_add_normM W hp] at h

/-- **C45 (`a_second_bound`, family-local)**: if `W.normSecond ≤ B`, then
`|W.aSecond| ≤ 2 B √ε` from `TC.ErrLEOnFam2Zero P S p ε`. -/
theorem a_second_bound_of_error [NeZero D] {ε B : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hS : W.normSecond ≤ B) : |W.aSecond| ≤ 2 * B * Real.sqrt ε := by
  calc |W.aSecond| ≤ 2 * Real.sqrt ε * W.normSecond := a_second_bound_norm_of_error W hP hp
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * B * Real.sqrt ε := by ring

/-- **C45 (two-list form, family-local)**: same as `a_second_bound_twoList` from
`TC.ErrLEOnFam2Zero P S HP.p ε`. -/
theorem a_second_bound_twoList_of_error [NeZero D] {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (hS : W.normSecond ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aSecond| ≤ 2 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [mul_assoc] using a_second_bound_of_error W hP (highP_mem_Icc HP) hS

/-- **C48 (`eq:rotation`, general `κ ≥ 0`, family-local)**: same as `mul_abs_ET_re_le` from
`TC.ErrLEOnFam2Zero P S p ε`. -/
theorem mul_abs_ET_re_le_of_error [NeZero D] {ε B κ : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 ≤ κ) (hFirst : |W.aFirst - κ * W.ET.re| ≤ 2 * B * Real.sqrt ε)
    (hNF : W.normFirst ≤ B) (hNS : W.normSecond ≤ B) :
    κ * |W.ET.re| ≤ 8 * B * Real.sqrt ε := by
  have h1 : |W.aFirst - (1 - p) * W.aSecond| ≤ 4 * B * Real.sqrt ε :=
    transfer_orders_le_of_error W hP hp hNF hNS
  have h2 : |W.aSecond| ≤ 2 * B * Real.sqrt ε := a_second_bound_of_error W hP hp hNS
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have h1p1 : 1 - p ≤ 1 := by linarith [hp.1]
  have h2' : |(1 - p) * W.aSecond| ≤ 2 * B * Real.sqrt ε := by
    rw [abs_mul, abs_of_nonneg h1p0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1p1).trans h2
  have heq : κ * W.ET.re =
      -(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond) + (1 - p) * W.aSecond := by
    ring
  calc κ * |W.ET.re| = |κ * W.ET.re| := by rw [abs_mul, abs_of_nonneg hκ]
    _ = |-(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond) + (1 - p) * W.aSecond| :=
        congrArg abs heq
    _ ≤ |-(W.aFirst - κ * W.ET.re) + (W.aFirst - (1 - p) * W.aSecond)| +
          |(1 - p) * W.aSecond| := abs_add_le _ _
    _ ≤ |-(W.aFirst - κ * W.ET.re)| + |W.aFirst - (1 - p) * W.aSecond| +
          |(1 - p) * W.aSecond| := add_le_add (abs_add_le _ _) le_rfl
    _ = |W.aFirst - κ * W.ET.re| + |W.aFirst - (1 - p) * W.aSecond| +
          |(1 - p) * W.aSecond| := by rw [abs_neg]
    _ ≤ 2 * B * Real.sqrt ε + 4 * B * Real.sqrt ε + 2 * B * Real.sqrt ε :=
        add_le_add (add_le_add hFirst h1) h2'
    _ = 8 * B * Real.sqrt ε := by ring

/-- **C48 (`eq:rotation`, family-local)**: same as `eq_rotation_of_a_first` from
`TC.ErrLEOnFam2Zero P S p ε`. -/
theorem eq_rotation_of_a_first_of_error [NeZero D] {ε B κ : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hκ : (3 : ℝ) / 4 ≤ κ)
    (hFirst : |W.aFirst - κ * W.ET.re| ≤ 2 * B * Real.sqrt ε)
    (hNF : W.normFirst ≤ B) (hNS : W.normSecond ≤ B) :
    |W.ET.re| ≤ (32 / 3) * B * Real.sqrt ε := by
  have h := mul_abs_ET_re_le_of_error W hP hp (by linarith) hFirst hNF hNS
  have h34 : (3 : ℝ) / 4 * |W.ET.re| ≤ κ * |W.ET.re| :=
    mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
  linarith

end UBackward

end

end Indefinite.LC
