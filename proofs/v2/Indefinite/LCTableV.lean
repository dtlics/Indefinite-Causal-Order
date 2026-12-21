import Indefinite.LCTableVA

/-!
# Regime-2 cancellation table, part B: `V`-variation cases 1–3 (`LCTableV`)

Claim C44, cases 1–3 of the cancellation table in order `first` at `τ = 0`: for the `V`-variation
`𝒟_V = ∑_{H ≠ I} B^V_H ∂_{V, H}` with `B^V_H = ∑_t B^V_{H t}`,
* **Case 1 (`tableV_later`):** every `V`-insertion at `t' > t` vanishes (`∂_{V, H} S_{t'}` is
  centered at `t'` by the fair sign `y_{t'}`);
* **Case 2 (`tableV_earlier`):** every `V`-insertion at `t' < t` vanishes (`B^V_{H t}` is supported
  up to `t` and centered at `t` by the fair sign `y_t`);
* **Case 3 (`tableV_same`):** summing the diagonal terms `t' = t` over `H ≠ I` and `t` gives
  `i κ L_*(θ)` via coin averaging at `t` (`C40(a)`) and `u`-calibration (`C40(d)`).

Combining Cases 1–3 gives `tableV_circuit`: `⟨v_first(θ) | Z_{h'} 𝒟_V v_first(θ)⟩ = i κ L_*(θ)`.
This file also defines the compressed prefix operator `prefixSL` and states `I_mul_Lstarθ_eq`, the
slot-`t` compression form of `i L_*(θ)` shared with `LCTableG` Case 4 (`tableG_B_later`), and
re-exports `Indefinite.LCTableVA`.  Consumers (`LCTableG`) import `Indefinite.LCTableV` only.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`), the cancellation table for order
`first`: "the `V` derivative at `t` inserts `i y_t H_{u_t}ᵀ Z_h` on the return path, with `Z_h` on
the input.  The two `y_t`'s cancel.  The fresh `u_t` trace gives `κ` by the calibration after
`(calibration)`, and averaging the current coin restores all `t` ... In every other term the last
insertion averages to zero."

**Plan.**  Tier C outline Part 5.3 (row `LCTableV`: imports `TCInterfaces`, LC C44 cases
1–3; consumer `LCTableG`, C44 cases 4–8, FL-22); lower-bound outline D14, C44 (1.G and 2.D cases
1–3), FL-21, FL-22 and §5.4 entry `LCTableV` (`tableV_later`, `tableV_earlier`, `tableV_same`).

## Contents

* `dvVAt` (with `dvV_eq_sum`, `dvVAt_of_pattern_false`).
* `BV_eq_compress_lt`, `suppLE_BV`, `ordFlipOddAt_BV`, `centeredTest_BV`, `BV_isHermitian`,
  `indepH'_BV`.
* `krausOf_dVB_v_of_not_ord`, `branchB2_conjTranspose_mul_dVB_v_ord`, `fairSignDeriv_boxB2_dVB_v`,
  `centeredIns_dVB_v`.
* **Cases 1–2:** `tableV_later` (`t < t'`) and `tableV_earlier` (`t' < t`).
* Shared `L_*` bridge (Case 3 and `LCTableG` Case 4): `prefixSL`, `suppLE_prefixSL`,
  `boxB2_compress_vField_mul_pathOne_Zh`, `I_mul_Lstarθ_eq`.
* **Case 3 and total `V`-circuit term:** `slot_compress_V_calib`, **`tableV_same`**, and
  **`tableV_circuit`**.

## Conventions & edge cases

* Every theorem holds for all `k : ℕ` (including `k = 0`, where `Finset.univ.erase 0 = ∅` and
  `1 - (4 ^ 0 : ℂ)⁻¹ = 0`) and all `P.L`.
* `tableV_later`, `tableV_earlier`, `I_mul_Lstarθ_eq`, `tableV_same` and `tableV_circuit` assume
  `hp : p ∈ Set.Icc (0 : ℝ) 1` so `boxA2 S p 0 0 0 θ` is an isometry (`boxA2_iso`).
* `tableV_later` and `tableV_earlier` hold for all `H : PIdx k` (never using `Tr H = 0`).

## Proof routes

1. `BV_eq_compress_lt`: unfold `WeightData.BV`, rewrite `if_pos ht`, factor `4 = 2 * 2`, rewrite
   `W.oEnv t r` and `wtOrdSignEnv t` via `oEnv_eq_diag`/`wtOrdSignEnv_eq_diag`, pull one
   `W.oEnv t r` left and one (`oEnv_mul_self`) right using `wtEnvReg_diagonal_commute` and
   `commute_ordKey_{Jref,uSupp,Est}`, apply `W.coin_average t`, absorb `wtOrdProjEnv t` into
   `wtOrdSignEnv t` (`wtOrdProjEnv_mul_wtOrdSignEnv` / `wtOrdSignEnv_mul_wtOrdProjEnv`), and apply
   `W.compressRefEnvSet_eq_of_subset` to reduce `univ.erase t` to `slotsLT P.L t` (using
   `Cu_past`/`c_past`/`Cv_past` for `hdep` and `commute_wtEnvReg_of_suppLT` + `suppLE_*` for `hact`).
2. `branchB2_conjTranspose_mul_dVB_v_ord`: expand `dVB_v` via `TC.krausOf`, `krausOf_boxB2`,
   `branchB2`, `flipWire`, `rotGen`, `S.conjTranspose_coreOp`, `S.coreOp_mul_coreOp`,
   `Matrix.single_mul_single_*`, `conjTranspose_gate2_mul`, and `star (amp2 k) * amp2 k =
   (2 * 2 ^ k : ℂ)⁻¹`.  The path-`.zero` projector of `rotGen` kills the outward piece, leaving
   `h₁ = h + f + f'` in `Fin 2` and `single v u 1 * pauli H * single u' v' 1 = pauli H u u' •
   single v v' 1`.
3. `boxB2_compress_vField_mul_pathOne_Zh`: `compress_eq_sum`, `krausOf_boxB2`, `Lab2.sum_univ`,
   `TC.Lens.op_apply` for `Lab2.vField`.  `S.pathProj .one * S.Zh` kills the outward piece and
   multiplies the `h`-return piece by `flowSign h`; summing over `f` and `u` cancels `star (amp2 k)
   * amp2 k`, and `∑ v v', B v v' • single v v' 1 = B`.
4. `I_mul_Lstarθ_eq`: unfold `WeightData.Lstarθ`, expand `W.Est s t r` by `W.E_expand`, pull
   `op1 (.slotOut t) (pauli L)ᵀ` outside `compressRefEnvSet (slotsLE P.L s)` (via
   `commute_wtEnvReg_of_suppLT` + `suppLT_sampEnvSet` since `s < t`), apply `cancel_backwards` at
   `t + 1`, cancel `midOp t`, apply `slot_compression` with `refEnv_op1_slotOut_eq_regOp`,
   `slotBox_compress_of_true`, `boxB2_compress_vField_mul_pathOne_Zh`, `blankProj_mulVec_history`,
   and identify `Complex.I • ∑ h, flowSign h • ... = rotGen S .one ...`.
5. `slot_compress_V_calib`: entrywise on `(ω₁, ω₂)`.  Both sides vanish unless `m₁ = m₂`,
   `q₁ = q₂`, `κ₁ t = κ₂ t = none`.  Expand `slotOp_apply` and `krausOf_dVB_v_of_not_ord`, restrict
   to `.ord f u v` and `.ord f' u' v'`.  By `(W.Ui_uSupp t r _).preserve`, `f = f'` and the
   intermediate `v` equals `v`; by `dependsOnlyU`, `W.Ui` is independent of `(f, v)`.  Apply
   `branchB2_conjTranspose_mul_dVB_v_ord`, `flowSign f * flowSign (h + f) = flowSign h`, sum over
   `f` and `v, v'`, identify `(2^k)⁻¹ ∑ u u', W.Ui ... * pauli H u u'` with `wtAvAt (.slotIn t)
   (W.Ui t r (pauli H)ᵀ * op1 (.slotIn t) (pauli H)ᵀ)`, and apply `W.calib_u_eq t r`.
6. `tableV_same`: restrict `t` to `slotsB P`, rewrite `W.BV H t` by `BV_eq_compress_lt`, expand
   `W.Est s t r` by `W.E_expand`, move `W.Ds s r (pauli L)` left past `wtOrdSignEnv t * W.Ui t r
   (pauli H)ᵀ`, cancel backwards to `t + 1`, cancel `midOp t`, move `SuppLT t` factors past `(S_t)ᴴ`
   and `E_{H, t}` (`slotOp_conjTranspose_mul_liftRun`, `liftRun_mul_slotOp`), apply
   `slot_compress_V_calib`, slide `sampEnvSet` back (`liftData_mul_liftRun`, `liftRun_mul_blankProj`),
   collapse `slotsLT P.L t` to `slotsLE P.L s` (`W.compressRefEnvSet_eq_of_subset`), swap the
   `(t, s)` sum to `(s, t)`, and close with `I_mul_Lstarθ_eq`.

Private helpers go in the namespace `Indefinite.LC.LCTableVAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

/-! ### Single-slot `V`-derivative vector -/

section DvVAt

variable {k D : ℕ}

/-- Single-slot `V`-derivative insertion vector at slot `t'` in order `first` at `τ = 0`. -/
def dvVAt (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (H : PIdx k) (t' : Fin P.L) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
    (insAt P t' (slotOp P (Ref k) 0 (dVB_v S H θ) t')) (basisInput S false)

theorem dvV_eq_sum {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (H : PIdx k) (θ : Theta2 k) :
    W.dvV H θ = ∑ t' : Fin P.L, dvVAt S p P H t' θ :=
  rfl

theorem dvVAt_of_pattern_false (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (H : PIdx k) {t' : Fin P.L} (ht' : P.pattern t' = false) (θ : Theta2 k) :
    dvVAt S p P H t' θ = 0 := by
  unfold dvVAt
  rw [slotOp_eq_zero_of_false P _ ht', runWith_insAt_zero]

end DvVAt

/-! ### Coin-averaged form, support, centering and Hermiticity of `BV` -/

section BVProps

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

namespace LCTableVAux

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

private theorem liftRun_sum {ι : Type*} {R LA LB : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRun P (∑ i ∈ s, X i) = ∑ i ∈ s, liftRun P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftRun]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftRun_add, ih]

private theorem lift_sum {ι : Type*} {R LA LB : Type}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (s : Finset ι) (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    lift P (∑ i ∈ s, X i) = ∑ i ∈ s, lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lift_add, ih]

private theorem star_amp2_mul_amp2 (k : ℕ) : star (amp2 k) * amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  simp only [amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

private theorem oEnv_congr (W : WeightData S p P) (s : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : r s = r' s) : W.oEnv s r = W.oEnv s r' := by
  simp only [WeightData.oEnv, h]

private theorem Ui_congr (W : WeightData S p P) (i : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : ∀ j : Fin P.L, (j : ℕ) < i → r j = r' j) (Q : CMatrix (TC.Dat k)) :
    W.Ui i r Q = W.Ui i r' Q := by
  simp only [WeightData.Ui, W.c_past i r r' h, W.Cu_past i r r' h]

private theorem Jref_congr (W : WeightData S p P) (s : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) : W.Jref s r = W.Jref s r' := by
  simp only [WeightData.Jref, W.c_past s r r' h, W.Cu_past s r r' h]

private theorem Rs_congr (W : WeightData S p P) (s : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) : W.Rs s r = W.Rs s r' := by
  simp only [WeightData.Rs, W.Cv_past s r r' h]

private theorem Ds_congr (W : WeightData S p P) (s : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) (Q : CMatrix (TC.Dat k)) :
    W.Ds s r Q = W.Ds s r' Q := by
  simp only [WeightData.Ds, Rs_congr W s h]

private theorem Est_congr (W : WeightData S p P) (s t : Fin P.L) {r r' : Fin P.L → W.Sm}
    (h : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j) : W.Est s t r = W.Est s t r' := by
  simp only [WeightData.Est, Rs_congr W s h]

private theorem commute_refEnvZh'_envToRefEnv (X : CMatrix (Env2 P.L k)) :
    Commute (refEnvZh' P k (Lab2 k) (Lab2 k)) (envToRefEnv X) := by
  show refEnvZh' P k (Lab2 k) (Lab2 k) * envToRefEnv X =
    envToRefEnv X * refEnvZh' P k (Lab2 k) (Lab2 k)
  simp only [refEnvZh', envToRefEnv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem commute_suppLT_regOp {t : Fin P.L} {Z : CMatrix (RefEnv2 P.L k)}
    (hZ : SuppLT (t : ℕ) Z) (Q : CMatrix (Lab2 k ⊕ Lab2 k)) :
    Commute Z (regOp t Q) := by
  let qval (c c' : Option (Lab2 k ⊕ Lab2 k)) : ℂ :=
    c.elim 0 fun l => c'.elim 0 fun l' => Q l l'
  have hcut_upd : ∀ (κ : Env2 P.L k) (c : Option (Lab2 k ⊕ Lab2 k)),
      cutEnv (t : ℕ) (Function.update κ t c) = cutEnv (t : ℕ) κ := fun κ c => funext fun l => by
    simp only [cutEnv_apply]; split_ifs with hlt
    · exact Function.update_of_ne (Fin.ne_of_lt hlt) _ _
    · rfl
  have hreg : ∀ (r₁ r₂ : Ref k) (κ κ' : Env2 P.L k),
      (regOp t Q : CMatrix (RefEnv2 P.L k)) (r₁, κ) (r₂, κ') =
        if r₁ = r₂ ∧ Function.update κ t none = Function.update κ' t none
        then qval (κ t) (κ' t) else 0 := by
    intro r₁ r₂ κ κ'
    simp only [regOp, qval]
    by_cases hr : r₁ = r₂
    · simp [hr]
    · simp [hr]
  show Z * (regOp t Q : CMatrix (RefEnv2 P.L k)) = (regOp t Q : CMatrix (RefEnv2 P.L k)) * Z
  ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
  have hstep1 : (Z * (regOp t Q : CMatrix (RefEnv2 P.L k))) (r₁, κ₁) (r₂, κ₂) =
      (if ∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → l ≠ t → κ₁ l = κ₂ l
       then Z (r₁, cutEnv (t : ℕ) κ₁) (r₂, cutEnv (t : ℕ) κ₂) else 0) *
        qval (κ₁ t) (κ₂ t) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single (Function.update κ₂ t (κ₁ t))]
      · rw [hreg, if_pos ⟨rfl, by simp [Function.update_idem]⟩, Function.update_self,
          hZ r₁ r₂ κ₁ (Function.update κ₂ t (κ₁ t)), hcut_upd]
        have hiff : (∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → κ₁ l = Function.update κ₂ t (κ₁ t) l) ↔
            (∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → l ≠ t → κ₁ l = κ₂ l) := by
          constructor <;> intro h l hl
          · intro hlt; simpa [Function.update_of_ne hlt] using h l hl
          · by_cases hlt : l = t
            · subst hlt; simp
            · simpa [Function.update_of_ne hlt] using h l hl hlt
        rw [if_congr hiff rfl rfl]
      · intro κ' _ hne
        rw [hreg]
        by_cases hu : Function.update κ' t none = Function.update κ₂ t none
        · rw [hZ r₁ r₂ κ₁ κ']
          split_ifs with hall
          · exfalso; apply hne; funext l
            by_cases hlt : l = t
            · subst hlt; simpa using (hall l le_rfl).symm
            · simpa [Function.update_of_ne hlt] using congrFun hu l
          · simp
          · simp
          · simp
        · simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by rw [hreg]; simp [hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep2 : ((regOp t Q : CMatrix (RefEnv2 P.L k)) * Z) (r₁, κ₁) (r₂, κ₂) =
      qval (κ₁ t) (κ₂ t) *
        (if ∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → l ≠ t → κ₁ l = κ₂ l
         then Z (r₁, cutEnv (t : ℕ) κ₁) (r₂, cutEnv (t : ℕ) κ₂) else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single (Function.update κ₁ t (κ₂ t))]
      · rw [hreg, if_pos ⟨rfl, by simp [Function.update_idem]⟩, Function.update_self,
          hZ r₁ r₂ (Function.update κ₁ t (κ₂ t)) κ₂, hcut_upd]
        have hiff : (∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → Function.update κ₁ t (κ₂ t) l = κ₂ l) ↔
            (∀ l : Fin P.L, (t : ℕ) ≤ (l : ℕ) → l ≠ t → κ₁ l = κ₂ l) := by
          constructor <;> intro h l hl
          · intro hlt; simpa [Function.update_of_ne hlt] using h l hl
          · by_cases hlt : l = t
            · subst hlt; simp
            · simpa [Function.update_of_ne hlt] using h l hl hlt
        rw [if_congr hiff rfl rfl]
      · intro κ' _ hne
        rw [hreg]
        by_cases hu : Function.update κ₁ t none = Function.update κ' t none
        · rw [if_pos ⟨rfl, hu⟩, hZ r₁ r₂ κ' κ₂]
          split_ifs with hall
          · exfalso; apply hne; funext l
            by_cases hlt : l = t
            · subst hlt; simpa using hall l le_rfl
            · simpa [Function.update_of_ne hlt] using (congrFun hu l).symm
          · simp
        · rw [if_neg (fun h => hu h.2), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun κ' _ => by rw [hreg]; simp [hr'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep1, hstep2, mul_comm]

private theorem liftData_mul_blankProj (G : CMatrix (Fin D)) (t : Fin P.L) :
    liftData P (Ref k) (Lab2 k) (Lab2 k) G * blankProj P (Ref k) (Lab2 k) (Lab2 k) t =
      blankProj P (Ref k) (Lab2 k) (Lab2 k) t * liftData P (Ref k) (Lab2 k) (Lab2 k) G := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul, liftData,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hrκ : r₁ = r₂ ∧ κ₁ = κ₂
  · rw [hrκ.2]; split_ifs <;> simp
  · by_cases hr : r₁ = r₂
    · have hκ : κ₁ ≠ κ₂ := fun h => hrκ ⟨hr, h⟩
      simp [hκ]
    · simp [hr]

private theorem krausOf_dVB_v (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (dVB_v S H θ) l = rotGen S .zero (gate2 θ.V) (pauli H) * branchB2 S θ l := by
  ext x y
  simp only [dVB_v, TC.krausOf_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← TC.krausOf_apply (boxB2 S θ) l x' y, krausOf_boxB2]

private theorem coreOp_sum_right {ι : Type*} (S : TC.Sectors k D)
    (P' : Matrix TC.Path TC.Path ℂ) (Q' : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Finset ι) (A : ι → CMatrix (TC.Dat k)) :
    S.coreOp P' Q' (∑ i ∈ s, A i) = ∑ i ∈ s, S.coreOp P' Q' (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TC.Sectors.coreOp_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TC.Sectors.coreOp_add_right, ih]

private theorem sum_single_smul_eq {α : Type*} [Fintype α] [DecidableEq α] (B : CMatrix α) :
    ∑ v : α, ∑ v' : α, B v v' • Matrix.single v v' (1 : ℂ) = B := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro v' _ hv'; simp [hv']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv; exact Finset.sum_eq_zero fun v' _ => by simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem single_mul_mul_single {α : Type*} [Fintype α] [DecidableEq α]
    (v u u' v' : α) (A : CMatrix α) :
    Matrix.single v u (1 : ℂ) * A * Matrix.single u' v' 1 =
      A u u' • Matrix.single v v' 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single u']
  · rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hvi : v = i <;> by_cases hvj : v' = j <;> simp [hvi, hvj]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mul_single_conj_mul_single {α : Type*} [Fintype α] [DecidableEq α]
    (G1 G2 V : CMatrix α) (hV : Vᴴ * V = 1) (A : CMatrix α) (v u u' v' : α) :
    G1 * (Matrix.single v u (1 : ℂ) * Vᴴ) * (V * A * Matrix.single u' v' 1 * G2) =
      A u u' • (G1 * Matrix.single v v' 1 * G2) := by
  have h1 : G1 * (Matrix.single v u (1 : ℂ) * Vᴴ) * (V * A * Matrix.single u' v' 1 * G2) =
      G1 * (Matrix.single v u 1 * (Vᴴ * V) * A * Matrix.single u' v' 1) * G2 := by
    simp only [Matrix.mul_assoc]
  rw [h1, hV, Matrix.mul_one, single_mul_mul_single, Matrix.mul_smul, Matrix.smul_mul]

private theorem flowSign_mul_add (h f : Fin 2) :
    (flowSign f : ℂ) * (flowSign (h + f) : ℂ) = (flowSign h : ℂ) := by
  fin_cases h <;> fin_cases f <;> simp

private theorem compressRefEnvSet_smul_sum {ι : Type*} (W : WeightData S p P)
    (I : Finset (Fin P.L)) (c : ℂ) (s : Finset ι)
    (X : ι → (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressRefEnvSet I (fun r => c • ∑ i ∈ s, X i r) =
      c • ∑ i ∈ s, W.compressRefEnvSet I (X i) := by
  simp only [WeightData.compressRefEnvSet, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem outField_op_submatrix_inr (A : CMatrix (TC.Dat k)) :
    ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).op A).submatrix Sum.inr Sum.inr =
      Lab2.vField.op A := by
  ext l₁ l₂
  simp only [Matrix.submatrix_apply, TC.Lens.op_apply, TC.Lens.link, TC.HasData.outField,
    TC.Lens.sum, Sum.elim_inr, Sum.map_inr, Sum.inr.injEq]

private theorem slotInLens_get_ord {L k : ℕ} (t : Fin L) (κ : Env2 L k)
    (f : Fin 2) (u v : TC.Dat k) :
    (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).get
      (Function.update κ t (some (Sum.inr (.ord f u v)))) = some u := by
  simp [TC.slotInLens, TC.Lens.pi, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, Lab2.uField]

private theorem slotInLens_set_ord {L k : ℕ} (t : Fin L) (κ : Env2 L k)
    (f : Fin 2) (u v w : TC.Dat k) :
    (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).set
      (Function.update κ t (some (Sum.inr (.ord f u v)))) w =
    Function.update κ t (some (Sum.inr (.ord f w v))) := by
  simp [TC.slotInLens, TC.Lens.pi, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, Lab2.uField,
    Function.update_idem]

private theorem slotOutLens_get_ord {L k : ℕ} (t : Fin L) (κ : Env2 L k)
    (f : Fin 2) (u v : TC.Dat k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).get
      (Function.update κ t (some (Sum.inr (.ord f u v)))) = some v := by
  simp [TC.slotOutLens, TC.Lens.pi, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, Lab2.vField]

private theorem slotOutLens_set_ord {L k : ℕ} (t : Fin L) (κ : Env2 L k)
    (f : Fin 2) (u v w : TC.Dat k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).set
      (Function.update κ t (some (Sum.inr (.ord f u v)))) w =
    Function.update κ t (some (Sum.inr (.ord f u w))) := by
  simp [TC.slotOutLens, TC.Lens.pi, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, Lab2.vField,
    Function.update_idem]

private theorem inner_mulVec_conj {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : CMatrix α) (x y : α → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (C *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * B * C) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

private theorem sum_slotsB_slotsA_eq {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (g : Fin P.L → Fin P.L → ℂ) :
    ∑ t ∈ slotsB P,
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t), g s t =
    ∑ s ∈ slotsA P,
      ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t), g s t := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hL : ∀ s : Fin P.L,
      ∑ t ∈ slotsB P, (if P.pattern s = false ∧ (s : ℕ) < t then g s t else 0) =
      if P.pattern s = false then
        ∑ t : Fin P.L, if P.pattern t = true ∧ (s : ℕ) < t then g s t else 0
      else 0 := by
    intro s
    by_cases hs : P.pattern s = false
    · simp only [hs, true_and, ↓reduceIte, slotsB, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : P.pattern t = true <;> simp [ht]
    · simp [hs]
  simp_rw [hL]
  rw [← Finset.sum_filter]
  rfl

end LCTableVAux

/-- **Coin-averaged, slot-reduced form of `BV H t`** (FL-21): averaging the sampling coin at slot
`t` (`W.coin_average t`) and cancelling slots `> t` (`W.compressRefEnvSet_eq_of_subset`) reduces
`W.BV H t` to a compression over `slotsLT P.L t`. -/
theorem BV_eq_compress_lt (W : WeightData S p P) (H : PIdx k) {t : Fin P.L}
    (ht : P.pattern t = true) :
    W.BV H t = W.compressRefEnvSet (slotsLT P.L t) fun r =>
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
        (4 ^ k : ℂ)⁻¹ • ((2 : ℂ) •
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * W.Est s t r))) := by
  let F := Finset.univ.filter fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t
  let Y (r : Fin P.L → W.Sm) : CMatrix (RefEnv2 P.L k) :=
    ∑ s ∈ F, (4 ^ k : ℂ)⁻¹ • ((2 : ℂ) •
      (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
        envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * W.Est s t r)))
  have hrewrite : ∀ r : Fin P.L → W.Sm,
      (∑ s ∈ F, (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
        (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
          W.Jref s r * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)))) =
      (2 : ℂ) • (envToRefEnv (W.oEnv t r) * Y r * envToRefEnv (W.oEnv t r)) := by
    intro r
    simp only [Y, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : s ≠ t := Fin.ne_of_lt hs.2
    rw [show (4 : ℂ) • (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
          W.Jref s r * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) =
        (2 : ℂ) • ((2 : ℂ) • (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
          W.Jref s r * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r))) by rw [smul_smul]; norm_num]
    rw [smul_comm (2 : ℂ) (4 ^ k : ℂ)⁻¹]
    congr 2
    have hot := oEnv_mul_self W t r
    have hA : W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t =
        W.oEnv t r * (W.oEnv s r * wtOrdSignEnv s) * (wtOrdSignEnv t * W.oEnv t r) := by
      have c_os_ot : Commute (W.oEnv s r) (W.oEnv t r) := by
        rw [oEnv_eq_diag W s r, oEnv_eq_diag W t r]; exact wtEnvReg_diagonal_commute _ _ _ _
      have c_ot_ss : Commute (W.oEnv t r) (wtOrdSignEnv s) := by
        rw [oEnv_eq_diag W t r, wtOrdSignEnv_eq_diag s]; exact wtEnvReg_diagonal_commute _ _ _ _
      have c_ot_st : Commute (W.oEnv t r) (wtOrdSignEnv t) := by
        rw [oEnv_eq_diag W t r, wtOrdSignEnv_eq_diag t]; exact wtEnvReg_diagonal_commute _ _ _ _
      calc W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t
          = W.oEnv s r * (W.oEnv t r * W.oEnv t r) * wtOrdSignEnv s * wtOrdSignEnv t := by rw [hot]
        _ = (W.oEnv s r * W.oEnv t r) * (W.oEnv t r * wtOrdSignEnv s) * wtOrdSignEnv t := by
            simp only [Matrix.mul_assoc]
        _ = (W.oEnv t r * W.oEnv s r) * (wtOrdSignEnv s * W.oEnv t r) * wtOrdSignEnv t := by
            rw [c_os_ot.eq, c_ot_ss.eq]
        _ = W.oEnv t r * (W.oEnv s r * wtOrdSignEnv s) * (W.oEnv t r * wtOrdSignEnv t) := by
            simp only [Matrix.mul_assoc]
        _ = W.oEnv t r * (W.oEnv s r * wtOrdSignEnv s) * (wtOrdSignEnv t * W.oEnv t r) := by
            rw [c_ot_st.eq]
    have c_st_J : Commute (envToRefEnv (wtOrdSignEnv t)) (W.Jref s r) := by
      rw [wtOrdSignEnv_eq_diag t]; exact commute_ordKey_Jref W t s r _
    have c_ot_J : Commute (envToRefEnv (W.oEnv t r)) (W.Jref s r) := by
      rw [oEnv_eq_diag W t r]; exact commute_ordKey_Jref W t s r _
    have c_ot_UE : Commute (W.oEnv t r) (W.Ui t r (pauli H)ᵀ * W.Est s t r) := by
      rw [oEnv_eq_diag W t r]
      exact (commute_ordKey_uSupp (W.Ui_uSupp t r _) t _).mul_right
        (commute_ordKey_Est W t hne r _)
    rw [hA, envToRefEnv_mul (W.oEnv t r * _), envToRefEnv_mul (W.oEnv t r),
      envToRefEnv_mul (wtOrdSignEnv t)]
    refine congrArg ((2 : ℂ) • ·) ?_
    calc envToRefEnv (W.oEnv t r) * envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
          (envToRefEnv (wtOrdSignEnv t) * envToRefEnv (W.oEnv t r)) * W.Jref s r *
          envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)
        = envToRefEnv (W.oEnv t r) * envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
          envToRefEnv (wtOrdSignEnv t) * (envToRefEnv (W.oEnv t r) * W.Jref s r) *
          envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r) := by simp only [Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv t r) * envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
          (envToRefEnv (wtOrdSignEnv t) * W.Jref s r) *
          (envToRefEnv (W.oEnv t r) * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) := by
          rw [c_ot_J.eq]; simp only [Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv t r) * envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
          (W.Jref s r * envToRefEnv (wtOrdSignEnv t)) *
          (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r) * envToRefEnv (W.oEnv t r)) := by
          rw [c_st_J.eq, (commute_envToRefEnv c_ot_UE).eq]
      _ = envToRefEnv (W.oEnv t r) *
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * W.Est s t r)) *
          envToRefEnv (W.oEnv t r) := by
          rw [Matrix.mul_assoc (wtOrdSignEnv t), envToRefEnv_mul (wtOrdSignEnv t)]
          simp only [Matrix.mul_assoc]
  have habsorb : ∀ r : Fin P.L → W.Sm,
      envToRefEnv (wtOrdProjEnv t) * Y r * envToRefEnv (wtOrdProjEnv t) = Y r := by
    intro r
    simp only [Y, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : s ≠ t := Fin.ne_of_lt hs.2
    refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (congrArg ((2 : ℂ) • ·) ?_)
    have c_p_os : Commute (wtOrdProjEnv t) (W.oEnv s r * wtOrdSignEnv s) := by
      rw [wtOrdProjEnv_eq_diag t, oEnv_eq_diag W s r, wtOrdSignEnv_eq_diag s]
      exact (wtEnvReg_diagonal_commute _ _ _ _).mul_right (wtEnvReg_diagonal_commute _ _ _ _)
    have c_p_J : Commute (envToRefEnv (wtOrdProjEnv t)) (W.Jref s r) := by
      rw [wtOrdProjEnv_eq_diag t]; exact commute_ordKey_Jref W t s r _
    have c_p_UE : Commute (wtOrdProjEnv t) (W.Ui t r (pauli H)ᵀ * W.Est s t r) := by
      rw [wtOrdProjEnv_eq_diag t]
      exact (commute_ordKey_uSupp (W.Ui_uSupp t r _) t _).mul_right
        (commute_ordKey_Est W t hne r _)
    calc envToRefEnv (wtOrdProjEnv t) *
          (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * W.Est s t r)) *
          envToRefEnv (wtOrdProjEnv t)
        = (envToRefEnv (wtOrdProjEnv t) * envToRefEnv (W.oEnv s r * wtOrdSignEnv s)) *
          W.Jref s r *
          (envToRefEnv (wtOrdSignEnv t * (W.Ui t r (pauli H)ᵀ * W.Est s t r)) *
            envToRefEnv (wtOrdProjEnv t)) := by
          rw [Matrix.mul_assoc (wtOrdSignEnv t)]; simp only [Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
          (envToRefEnv (wtOrdProjEnv t) * W.Jref s r) *
          (envToRefEnv (wtOrdSignEnv t) *
            (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r) * envToRefEnv (wtOrdProjEnv t))) := by
          rw [(commute_envToRefEnv c_p_os).eq, envToRefEnv_mul (wtOrdSignEnv t)]
          simp only [Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
          ((envToRefEnv (wtOrdProjEnv t) * envToRefEnv (wtOrdSignEnv t) *
              envToRefEnv (wtOrdProjEnv t)) *
            envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) := by
          rw [c_p_J.eq, ← (commute_envToRefEnv c_p_UE).eq]
          simp only [Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
          envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * W.Est s t r) := by
          rw [← envToRefEnv_mul, ← envToRefEnv_mul, wtOrdProjEnv_mul_wtOrdSignEnv,
            wtOrdSignEnv_mul_wtOrdProjEnv, ← envToRefEnv_mul, ← Matrix.mul_assoc]
  rw [WeightData.BV, if_pos ht]
  change W.compressRefEnv (fun r => ∑ s ∈ F, (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
      (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
        W.Jref s r * envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)))) =
    W.compressRefEnvSet (slotsLT P.L t) Y
  simp_rw [hrewrite]
  rw [W.coin_average t Y]
  simp_rw [habsorb]
  refine W.compressRefEnvSet_eq_of_subset
    (fun j hj => by
      simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hj, Finset.mem_univ j⟩)
    Y
    (fun r r' hlt hge => by
      have hlt' : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j := fun j hj =>
        hlt j (by simp [slotsLT, Fin.lt_def.mpr hj])
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hslt : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j := fun j hj => hlt' j (hj.trans hs.2)
      rw [LCTableVAux.oEnv_congr W s (hlt' s hs.2),
        LCTableVAux.Jref_congr W s hslt,
        LCTableVAux.Ui_congr W t hlt',
        LCTableVAux.Est_congr W s t hslt])
    (fun r j hj hjnot M => by
      have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
      have hge : (t : ℕ) + 1 ≤ (j : ℕ) := by
        have hnotlt : ¬(j : ℕ) < t := fun h => hjnot (by simp [slotsLT, Fin.lt_def.mpr h])
        have hne : (j : ℕ) ≠ t := fun h => hjt (Fin.ext h)
        omega
      refine commute_wtEnvReg_of_suppLT ?_ hge M
      refine SuppLT.sum _ fun s hs => ?_
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hsle : (s : ℕ) + 1 ≤ (t : ℕ) + 1 := Nat.succ_le_succ hs.2.le
      refine SuppLT.smul (SuppLT.smul ?_ _) _
      rw [envToRefEnv_mul, envToRefEnv_mul, envToRefEnv_mul]
      exact (((((suppLE_oEnv W s r).mono hsle).mul ((suppLE_wtOrdSignEnv s).mono hsle)).mul
          ((suppLE_Jref W s r).mono hsle)).mul
        (((suppLE_wtOrdSignEnv t).mul (suppLE_Ui W t r (pauli H)ᵀ)).mul (suppLE_Est W hs.2 r))))

/-- `W.BV H t` is supported up to slot `t`. -/
theorem suppLE_BV (W : WeightData S p P) (H : PIdx k) (t : Fin P.L) :
    SuppLE (t : ℕ) (W.BV H t) := by
  by_cases ht : P.pattern t = true
  · rw [BV_eq_compress_lt W H ht]
    refine W.suppLE_compressRefEnvSet t (fun j hj => ?_) _ (fun r => ?_)
    · simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.le
    · refine SuppLT.sum _ fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine SuppLT.smul (SuppLT.smul ?_ _) _
      have hsle : (s : ℕ) + 1 ≤ (t : ℕ) + 1 := Nat.succ_le_succ hs.2.le
      rw [envToRefEnv_mul, envToRefEnv_mul, envToRefEnv_mul]
      exact (((((suppLE_oEnv W s r).mono hsle).mul ((suppLE_wtOrdSignEnv s).mono hsle)).mul
          ((suppLE_Jref W s r).mono hsle)).mul
        (((suppLE_wtOrdSignEnv t).mul (suppLE_Ui W t r (pauli H)ᵀ)).mul (suppLE_Est W hs.2 r)))
  · rw [WeightData.BV, if_neg ht]
    exact suppLT_zero _

/-- `W.BV H t` is ordinary-flip-odd at slot `t` (works with transferred-inverse weights `W.Ui`). -/
theorem ordFlipOddAt_BV (W : WeightData S p P) (H : PIdx k) (t : Fin P.L) :
    OrdFlipOddAt t (W.BV H t) := by
  by_cases ht : P.pattern t = true
  · rw [BV_eq_compress_lt W H ht]
    refine OrdFlipOddAt.sum _ fun r _ => ?_
    have hsamp : OrdFlipEvenAt t (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)) :=
      ordFlipEvenAt_of_suppLT (suppLT_sampEnvSet W (fun j hj => by
        simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj) r)
    refine (hsamp.conjTranspose.mul_odd (OrdFlipOddAt.sum _ fun s hs => ?_)).mul_even hsamp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine OrdFlipOddAt.smul (OrdFlipOddAt.smul ?_ _) _
    have hpre : OrdFlipEvenAt t (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r) :=
      ordFlipEvenAt_of_suppLT
        (((envToRefEnv_mul _ _ ▸ (suppLE_oEnv W s r).mul (suppLE_wtOrdSignEnv s)).mul
          (suppLE_Jref W s r)).mono hs.2)
    have hpost : OrdFlipEvenAt t (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) := by
      rw [envToRefEnv_mul]
      exact (ordFlipEvenAt_of_uSupp (W.Ui_uSupp t r _) t).mul
        (ordFlipEvenAt_Est W t (Fin.ne_of_lt hs.2) r)
    rw [Matrix.mul_assoc (wtOrdSignEnv t), envToRefEnv_mul (wtOrdSignEnv t)]
    exact hpre.mul_odd ((ordFlipOddAt_wtOrdSignEnv t).mul_even hpost)
  · simp [WeightData.BV, ht, ordFlipOddAt_zero]

/-- **Case 2 centering**: `W.BV H t` is a centered test at slot `t` for every `H : PIdx k`. -/
theorem centeredTest_BV (W : WeightData S p P) (H : PIdx k) (t : Fin P.L) (θ : Theta2 k) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t (W.BV H t) :=
  centeredTest_of_ordFlipOddAt (ordFlipOddAt_BV W H t) θ

/-- `W.BV H t` is Hermitian (used by `LCTableG` Case 8 for the `(V, G)` response setting). -/
theorem BV_isHermitian (W : WeightData S p P) (H : PIdx k) (t : Fin P.L) :
    (W.BV H t).IsHermitian := by
  by_cases ht : P.pattern t = true
  · simp only [WeightData.BV, if_pos ht]
    refine compressRefEnv_isHermitian W fun r => ?_
    show (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t), _)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : s ≠ t := Fin.ne_of_lt hs.2
    have hpat : P.pattern s ≠ P.pattern t := by rw [hs.1, ht]; decide
    have h4 : star ((4 ^ k : ℂ)⁻¹) = (4 ^ k : ℂ)⁻¹ := by simp
    have h4' : star (4 : ℂ) = (4 : ℂ) := by simp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h4, h4']
    congr 2
    have hA : (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t)).IsHermitian := by
      refine envToRefEnv_isHermitian ?_
      have hcomm : ∀ j₁ j₂ d₁ d₂,
          Commute (wtEnvReg (L := P.L) (k := k) j₁ (Matrix.diagonal d₁))
            (wtEnvReg j₂ (Matrix.diagonal d₂)) := wtEnvReg_diagonal_commute
      have hos := W.oEnv_isHermitian s r; have hot := W.oEnv_isHermitian t r
      have hss := wtOrdSignEnv_isHermitian (L := P.L) (k := k) s
      have hst := wtOrdSignEnv_isHermitian (L := P.L) (k := k) t
      rw [oEnv_eq_diag W s r] at hos ⊢
      rw [oEnv_eq_diag W t r] at hot ⊢
      rw [wtOrdSignEnv_eq_diag s] at hss ⊢
      rw [wtOrdSignEnv_eq_diag t] at hst ⊢
      exact isHermitian_mul_of_commute
        (isHermitian_mul_of_commute (isHermitian_mul_of_commute hos hot (hcomm _ _ _ _))
          hss ((hcomm _ _ _ _).mul_left (hcomm _ _ _ _)))
        hst (((hcomm _ _ _ _).mul_left (hcomm _ _ _ _)).mul_left (hcomm _ _ _ _))
    have hC : (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)).IsHermitian := by
      refine envToRefEnv_isHermitian ?_
      refine isHermitian_mul_of_commute
        (W.Ui_isHermitian t r (pauli_transpose_isHermitian H)) (W.Est_isHermitian hne r) ?_
      rw [W.E_expand hne r]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
        ((W.Ui_uSupp t r _).commute_op1_slotOut s _).mul_right
          ((W.Ui_uSupp t r _).commute_op1_slotOut t _)) _
    have cAB : Commute (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t))
        (W.Jref s r) := by
      simp only [envToRefEnv_mul, oEnv_eq_diag W, wtOrdSignEnv_eq_diag]
      exact (((commute_ordKey_Jref W s s r _).mul_left (commute_ordKey_Jref W t s r _)).mul_left
        (commute_ordKey_Jref W s s r _)).mul_left (commute_ordKey_Jref W t s r _)
    have cAC : Commute (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t))
        (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) := by
      refine commute_envToRefEnv ?_
      have hU := W.Ui_uSupp t r (pauli H)ᵀ
      simp only [oEnv_eq_diag W, wtOrdSignEnv_eq_diag]
      exact ((((commute_ordKey_uSupp hU s _).mul_left (commute_ordKey_uSupp hU t _)).mul_left
        (commute_ordKey_uSupp hU s _)).mul_left (commute_ordKey_uSupp hU t _)).mul_right
        ((((commute_ordKey_Est W s hne r _).mul_left (commute_ordKey_Est W t hne r _)).mul_left
          (commute_ordKey_Est W s hne r _)).mul_left (commute_ordKey_Est W t hne r _))
    have cBC : Commute (W.Jref s r) (envToRefEnv (W.Ui t r (pauli H)ᵀ * W.Est s t r)) := by
      rw [envToRefEnv_mul]
      exact (commute_Jref_Ui_of_pattern_ne W hpat r _).mul_right (commute_Jref_Est W s hne r)
    exact (isHermitian_mul_of_commute
      (isHermitian_mul_of_commute hA (W.Jref_isHermitian s r) cAB) hC (cAC.mul_left cBC)).eq
  · simp [WeightData.BV, ht, Matrix.isHermitian_zero]

/-- `W.BV H t` is independent of the reference qubit `h'` (for `LCTableG` Case 8). -/
theorem indepH'_BV (W : WeightData S p P) (H : PIdx k) (t : Fin P.L) :
    IndepH' (W.BV H t) := by
  by_cases ht : P.pattern t = true
  · simp only [WeightData.BV, if_pos ht]
    refine indepH'_compressRefEnv W fun r => IndepH'.sum _ fun s _ => ?_
    exact ((((indepH'_envToRefEnv _).mul (indepH'_Jref W s r)).mul (indepH'_envToRefEnv _)).smul
      _).smul _
  · simp [WeightData.BV, ht, indepH'_zero]

end BVProps

/-! ### Box-level `V`-derivative algebra and Cases 1–2 -/

section Cases12

variable {k D : ℕ}

/-- The `V`-derivative of box `B` vanishes on all non-ordinary labels. -/
theorem krausOf_dVB_v_of_not_ord (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k) {l : Lab2 k}
    (hl : l.isOrd = false) : TC.krausOf (dVB_v S H θ) l = 0 := by
  have hk : TC.krausOf (dVB_v S H θ) l = rotGen S .zero (gate2 θ.V) (pauli H) * branchB2 S θ l := by
    ext x y
    simp only [dVB_v, TC.krausOf_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← TC.krausOf_apply (boxB2 S θ) l x' y, krausOf_boxB2]
  rw [hk]
  cases l with
  | ord f u v => simp [Lab2.isOrd] at hl
  | mark f u v => simp [branchB2]
  | bot =>
    simp only [branchB2, rotGen, Finset.sum_mul, Matrix.smul_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ TC.Path.bot),
      TC.Sectors.coreOp_zero_left, smul_zero]
  | unused =>
    simp only [branchB2, rotGen, Finset.sum_mul, Matrix.smul_mul,
      TC.Sectors.coreOp_mul_unusedProj, smul_zero, Finset.sum_const_zero]

/-- Explicit formula for `(branchB2 S θ (.ord f u v))ᴴ * TC.krausOf (dVB_v S H θ) (.ord f' u' v')`,
used by both Case 1 (`fairSignDeriv_boxB2_dVB_v`) and Case 3 (`slot_compress_V_calib`). -/
theorem branchB2_conjTranspose_mul_dVB_v_ord (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k)
    (f f' : Fin 2) (u v u' v' : TC.Dat k) :
    (branchB2 S θ (.ord f u v))ᴴ * TC.krausOf (dVB_v S H θ) (.ord f' u' v') =
      ((2 * 2 ^ k : ℂ)⁻¹ * pauli H u u') •
        ∑ h : Fin 2, (Complex.I * (flowSign (h + f') : ℂ)) •
          S.coreOp (Matrix.single .one .one 1) (Matrix.single (h + f + f') h 1)
            ((gate2 θ.G (h + f + f'))ᴴ * Matrix.single v v' 1 * gate2 θ.G h) := by
  rw [LCTableVAux.krausOf_dVB_v]
  have hrhs_B : rotGen S .zero (gate2 θ.V) (pauli H) * branchB2 S θ (.ord f' u' v') =
      amp2 k • ∑ h : Fin 2, (Complex.I * (flowSign (h + f') : ℂ)) •
        S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f') h 1)
          (gate2 θ.V (h + f') * pauli H * Matrix.single u' v' 1 * gate2 θ.G h) := by
    rw [branchB2, Matrix.mul_smul, Matrix.mul_add]
    congr 1
    have hz1 : rotGen S .zero (gate2 θ.V) (pauli H) * flipWire S .zero .one f' 1 1 v' u' = 0 := by
      simp only [rotGen, flipWire, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
        TC.Sectors.coreOp_mul_coreOp]
      refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h _ => ?_
      rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ TC.Path.one),
        TC.Sectors.coreOp_zero_left, smul_zero]
    rw [hz1, zero_add]
    simp only [rotGen, flipWire, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h + f')]
    · simp only [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        mul_one]
      refine congrArg _ (congrArg (S.coreOp _ _) ?_)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gate2 θ.V (h + f'))ᴴ, conjTranspose_gate2_mul, Matrix.one_mul]
    · intro h₁ _ hh₁
      rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ hh₁, TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hrhs_B]
  set R := ∑ h : Fin 2, (Complex.I * (flowSign (h + f') : ℂ)) •
    S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f') h 1)
      (gate2 θ.V (h + f') * pauli H * Matrix.single u' v' 1 * gate2 θ.G h)
  rw [branchB2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    LCTableVAux.star_amp2_mul_amp2, Matrix.add_mul]
  have hz2' : (flipWire S .zero .one f 1 1 v u)ᴴ * R = 0 := by
    simp only [flipWire, R, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_single, star_one, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul,
      TC.Sectors.coreOp_mul_coreOp]
    refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ TC.Path.zero),
      TC.Sectors.coreOp_zero_left, smul_zero]
  rw [hz2', zero_add]
  have hmain : (flipWire S .one .zero f (gate2 θ.V) (gate2 θ.G) u v)ᴴ * R =
      pauli H u u' • ∑ h : Fin 2, (Complex.I * (flowSign (h + f') : ℂ)) •
        S.coreOp (Matrix.single .one .one 1) (Matrix.single (h + f + f') h 1)
          ((gate2 θ.G (h + f + f'))ᴴ * Matrix.single v v' 1 * gate2 θ.G h) := by
    simp only [flipWire, R, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h + f + f')]
    · have hadd : h + f + f' + f = h + f' := by
        fin_cases h <;> fin_cases f <;> fin_cases f' <;> decide
      simp only [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        mul_one, hadd]
      rw [smul_comm (pauli H u u')]
      refine congrArg ((Complex.I * (flowSign (h + f') : ℂ)) • ·) ?_
      rw [← TC.Sectors.coreOp_smul_right]
      refine congrArg (S.coreOp _ _) ?_
      exact LCTableVAux.mul_single_conj_mul_single (gate2 θ.G (h + f + f'))ᴴ (gate2 θ.G h)
        (gate2 θ.V (h + f')) (by rw [conjTranspose_gate2_mul]) (pauli H) v u u' v'
    · intro h₁ _ hh₁
      have hne : h₁ + f ≠ h + f' := by
        intro heq; apply hh₁
        have hadd' : h₁ + f + f = h + f' + f := congrArg (· + f) heq
        have hff1 : h₁ + f + f = h₁ := by fin_cases h₁ <;> fin_cases f <;> decide
        have hff2 : h + f' + f = h + f + f' := by fin_cases h <;> fin_cases f <;> fin_cases f' <;> decide
        exact hff1.symm.trans (hadd'.trans hff2)
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ hne, TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hmain, smul_smul]

/-- **Case 1 fair-sign derivative**: flipping `f ↦ f + 1` negates every diagonal Gram term
`(K_l)ᴴ K'_l` of `(boxB2 S θ, dVB_v S H θ)` (holds for all `H : PIdx k`). -/
theorem fairSignDeriv_boxB2_dVB_v (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k) :
    FairSignDeriv (boxB2 S θ) (dVB_v S H θ) := by
  refine ⟨flipLab2, fun l => ?_⟩
  cases l with
  | ord f u v =>
    rw [krausOf_boxB2]
    change (branchB2 S θ (.ord (f + 1) u v))ᴴ * TC.krausOf (dVB_v S H θ) (.ord (f + 1) u v) =
      -((branchB2 S θ (.ord f u v))ᴴ * TC.krausOf (dVB_v S H θ) (.ord f u v))
    rw [branchB2_conjTranspose_mul_dVB_v_ord, branchB2_conjTranspose_mul_dVB_v_ord,
      ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun h _ => ?_
    have hff : h + f + f = h := by fin_cases h <;> fin_cases f <;> decide
    have hff1 : h + (f + 1) + (f + 1) = h := by fin_cases h <;> fin_cases f <;> decide
    have hs : (flowSign (h + (f + 1)) : ℂ) = -(flowSign (h + f) : ℂ) := by
      fin_cases h <;> fin_cases f <;> simp
    rw [hff, hff1, hs, mul_neg, neg_smul]
  | mark f u v =>
    rw [krausOf_dVB_v_of_not_ord S H θ (l := flipLab2 (.mark f u v)) rfl,
      krausOf_dVB_v_of_not_ord S H θ (l := .mark f u v) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  | bot =>
    rw [krausOf_dVB_v_of_not_ord S H θ (l := flipLab2 .bot) rfl,
      krausOf_dVB_v_of_not_ord S H θ (l := .bot) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  | unused =>
    rw [krausOf_dVB_v_of_not_ord S H θ (l := flipLab2 .unused) rfl,
      krausOf_dVB_v_of_not_ord S H θ (l := .unused) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]

/-- The `V`-derivative slot insertion is centered at every slot `t'`. -/
theorem centeredIns_dVB_v (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (H : PIdx k) (t' : Fin P.L) (θ : Theta2 k) :
    CenteredIns P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t'
      (slotOp P (Ref k) 0 (dVB_v S H θ) t') := by
  by_cases ht' : P.pattern t' = true
  · exact fairSign_deriv_centered P _ _ 0 (dVB_v S H θ)
      ((fairSignDeriv_boxB2_dVB_v S H θ).slotBox_of_true P (boxA2 S p 0 0 0 θ) (boxB2 S θ) ht' 0)
  · rw [slotOp_eq_zero_of_false P _ (Bool.eq_false_iff.mpr ht')]
    exact centeredIns_zero t'

/-- **C44, Case 1 (`tableV_later`)**: every `V`-insertion at `t' > t` vanishes. -/
theorem tableV_later {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (H : PIdx k) {t t' : Fin P.L} (htt' : (t : ℕ) < t') (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
        dvVAt S p P H t' θ) = 0 := by
  unfold WeightData.vFirst dvVAt
  rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  have hX : SuppLT (t' : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BV H t) :=
    ((suppLT_zero_kron_one P _).mono (Nat.zero_le _)).mul ((suppLE_BV W H t).mono htt')
  exact insertion_last P _ _ hA hB (centeredIns_dVB_v S p P H t' θ) hX
    (fun _ _ => rfl) (insAt_self P t' _) (fun j hj => insAt_of_ne P (Fin.ne_of_gt hj) _)
    (insLocal_insAt P (keepsBlank_slotOp P 0 (dVB_v S H θ) t')) _ _

/-- **C44, Case 2 (`tableV_earlier`)**: every `V`-insertion at `t' < t` vanishes. -/
theorem tableV_earlier {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (H : PIdx k) {t t' : Fin P.L} (ht't : (t' : ℕ) < t) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
        dvVAt S p P H t' θ) = 0 := by
  unfold WeightData.vFirst dvVAt
  rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  have hZ : SuppLT (t : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
    (suppLT_zero_kron_one P _).mono (Nat.zero_le _)
  have hX : SuppLE (t : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BV H t) :=
    hZ.suppLE.mul (suppLE_BV W H t)
  exact test_last P _ _ hA hB hX ((centeredTest_BV W H t θ).mul_left hZ) (fun _ _ => rfl)
    (fun j hj => insAt_of_ne P (fun h => by subst h; exact Nat.not_lt.mpr hj ht't) _)
    (insLocal_insAt P (keepsBlank_slotOp P 0 (dVB_v S H θ) t')) _ _

end Cases12

/-! ### Shared `L_*` prefix & compression bridge (Case 3 and `LCTableG` Case 4) -/

section LstarBridge

variable {k D : ℕ}

/-- Compressed prefix operator of `A`-slot `s` and Pauli `L` on slots `≤ s`:
`𝒲_{≤ s}ᴴ (2 o_s x_s J_s(R) D_s(L)) 𝒲_{≤ s}`.  Shared between `I_mul_Lstarθ_eq`, `LCTableV` Case 3,
and `LCTableG` Case 4 (where `W.BG L s = -(κ / N) • prefixSL W s L`). -/
def prefixSL {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (L : PIdx k) : CMatrix (RefEnv2 P.L k) :=
  W.compressRefEnvSet (slotsLE P.L s) fun r =>
    (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
      envToRefEnv (W.Ds s r (pauli L)))

theorem suppLE_prefixSL {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (L : PIdx k) :
    SuppLE (s : ℕ) (prefixSL W s L) := by
  refine W.suppLE_compressRefEnvSet s (fun j hj => ?_) _ (fun r => ?_)
  · simp only [slotsLE, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
  · refine SuppLT.smul ?_ _; rw [envToRefEnv_mul]
    exact (((suppLE_oEnv W s r).mul (suppLE_wtOrdSignEnv s)).mul (suppLE_Jref W s r)).mul
      (suppLE_Ds W s r (pauli L))

/-- Box-level `B` compression of `v`-register operator `B` with `Π_1 Z_h` on the input (the
local computation inside `W.zetaVec t θ`). -/
theorem boxB2_compress_vField_mul_pathOne_Zh (S : TC.Sectors k D) (θ : Theta2 k)
    (B : CMatrix (TC.Dat k)) :
    (boxB2 S θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Lab2.vField.op B) * boxB2 S θ *
        (S.pathProj .one * S.Zh) =
      ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
          ((gate2 θ.G h)ᴴ * B * gate2 θ.G h) := by
  have hPZ : S.pathProj .one * S.Zh =
      ∑ h : Fin 2, (flowSign h : ℂ) • S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1) 1 := by
    have hmul : S.pathProj .one * S.Zh = S.coreOp (Matrix.single .one .one 1) !![1, 0; 0, -1] 1 := by
      simp only [TC.Sectors.pathProj, TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.coreOp,
        TC.Sectors.blockOp_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hmul, Fin.sum_univ_two]
    have hZ : (!![(1 : ℂ), 0; 0, -1] : CMatrix (Fin 2)) =
        (flowSign (0 : Fin 2) : ℂ) • Matrix.single 0 0 1 +
          (flowSign (1 : Fin 2) : ℂ) • Matrix.single 1 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hZ, TC.Sectors.coreOp_add_mid, TC.Sectors.coreOp_smul_mid, TC.Sectors.coreOp_smul_mid]
  have hBmul : ∀ l₁ l₂ : Lab2 k,
      Lab2.vField.op B l₁ l₂ • ((branchB2 S θ l₁)ᴴ * branchB2 S θ l₂ * (S.pathProj .one * S.Zh)) =
        match l₁, l₂ with
        | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ =>
          if f₁ = f₂ ∧ u₁ = u₂ then
            (B v₁ v₂ * (2 * (2 ^ k : ℂ))⁻¹) • ∑ h : Fin 2, (flowSign h : ℂ) •
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h)
          else 0
        | _, _ => 0 := by
    intro l₁ l₂
    cases l₁ with
    | ord f₁ u₁ v₁ =>
      cases l₂ with
      | ord f₂ u₂ v₂ =>
        have hop : Lab2.vField.op B (.ord f₁ u₁ v₁) (.ord f₂ u₂ v₂) =
            if f₁ = f₂ ∧ u₁ = u₂ then B v₁ v₂ else 0 := by
          simp only [TC.Lens.op_apply, TC.Lens.link, Lab2.vField]
          by_cases h : f₁ = f₂ ∧ u₁ = u₂
          · obtain ⟨rfl, rfl⟩ := h; simp
          · simp only [h, ↓reduceIte]
            have hne : Lab2.ord f₁ u₁ v₂ ≠ Lab2.ord f₂ u₂ v₂ := fun heq => by
              injection heq with hf hu _; exact h ⟨hf, hu⟩
            simp [hne]
        rw [hop]
        by_cases h : f₁ = f₂ ∧ u₁ = u₂
        · obtain ⟨rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩]
          have hright : branchB2 S θ (.ord f₁ u₁ v₂) * (S.pathProj .one * S.Zh) =
              amp2 k • ∑ h : Fin 2, (flowSign h : ℂ) •
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₁) h 1)
                  (gate2 θ.V (h + f₁) * Matrix.single u₁ v₂ 1 * gate2 θ.G h) := by
            rw [hPZ, branchB2, Matrix.smul_mul, Matrix.add_mul]
            congr 1
            have hz1 : flipWire S .zero .one f₁ 1 1 v₂ u₁ *
                ∑ h : Fin 2, (flowSign h : ℂ) •
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1) 1 = 0 := by
              simp only [flipWire, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul,
                TC.Sectors.coreOp_mul_coreOp]
              refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun h _ => ?_
              rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ TC.Path.one),
                TC.Sectors.coreOp_zero_left, smul_zero]
            rw [hz1, zero_add]
            simp only [flipWire, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_eq_single h]
            · simp only [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_same, mul_one]
            · intro h' _ hh'
              rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [Matrix.mul_assoc, hright]
          set R := ∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₁) h 1)
              (gate2 θ.V (h + f₁) * Matrix.single u₁ v₂ 1 * gate2 θ.G h)
          rw [branchB2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, smul_smul, smul_smul,
            mul_assoc (B v₁ v₂), LCTableVAux.star_amp2_mul_amp2]
          have hz2 : (flipWire S .zero .one f₁ 1 1 v₁ u₁)ᴴ * R = 0 := by
            simp only [flipWire, R, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
              Matrix.conjTranspose_single, star_one, Finset.sum_mul, Finset.mul_sum,
              Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp]
            refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h _ => ?_
            rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ TC.Path.zero),
              TC.Sectors.coreOp_zero_left, smul_zero]
          rw [hz2, zero_add]
          dsimp only
          rw [if_pos ⟨rfl, rfl⟩]
          congr 1
          simp only [flipWire, R, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single h]
          · simp only [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_same, mul_one]
            refine congrArg _ (congrArg (S.coreOp _ _) ?_)
            have h1 := LCTableVAux.mul_single_conj_mul_single (gate2 θ.G h)ᴴ (gate2 θ.G h)
              (gate2 θ.V (h + f₁)) (by rw [conjTranspose_gate2_mul]) 1 v₁ u₁ u₁ v₂
            rw [Matrix.mul_one, Matrix.one_apply_eq, one_smul] at h1
            exact h1
          · intro h₁ _ hh₁
            have hne : h₁ + f₁ ≠ h + f₁ := fun heq => hh₁ (add_right_cancel heq)
            rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ hne, TC.Sectors.coreOp_zero_mid, smul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · dsimp only; rw [if_neg h, zero_smul, if_neg h]
      | mark _ _ _ => simp [branchB2]
      | bot => simp [TC.Lens.op_apply, TC.Lens.link, Lab2.vField]
      | unused => simp [TC.Lens.op_apply, TC.Lens.link, Lab2.vField]
    | mark _ _ _ => simp [branchB2]
    | bot => simp [TC.Lens.op_apply, TC.Lens.link, Lab2.vField]
    | unused => simp [TC.Lens.op_apply, TC.Lens.link, Lab2.vField]
  rw [compress_eq_sum, krausOf_boxB2, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_one, hBmul]
  rw [Lab2.sum_univ]
  simp only [Finset.sum_const_zero, add_zero]
  have hcollapse : ∀ (f₁ : Fin 2) (u₁ v₁ : TC.Dat k),
      ∑ l₂ : Lab2 k,
        (match Lab2.ord f₁ u₁ v₁, l₂ with
        | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ =>
          if f₁ = f₂ ∧ u₁ = u₂ then
            (B v₁ v₂ * (2 * (2 ^ k : ℂ))⁻¹) • ∑ h : Fin 2, (flowSign h : ℂ) •
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h)
          else 0
        | _, _ => 0) =
      ∑ v₂ : TC.Dat k, (B v₁ v₂ * (2 * (2 ^ k : ℂ))⁻¹) • ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
          ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h) := by
    intro f₁ u₁ v₁
    rw [Lab2.sum_univ]
    simp only [Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single f₁]
    · rw [Finset.sum_eq_single u₁]
      · simp
      · intro u₂ _ hu; simp [hu.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro f₂ _ hf; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hf.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcancel : (2 : ℂ) * ((2 ^ k : ℂ) * (2 * (2 ^ k : ℂ))⁻¹) = 1 := by
    have h2 : (2 : ℂ) * 2 ^ k ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k two_ne_zero)
    rw [← mul_assoc, mul_inv_cancel₀ h2]
  have hcd : (Fintype.card (TC.Dat k) : ℂ) = 2 ^ k := by simp [TC.Dat]
  calc (2 : ℕ) • (Fintype.card (TC.Dat k) • ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
          (B v₁ v₂ * (2 * (2 ^ k : ℂ))⁻¹) • ∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
              ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h))
      = ((2 : ℂ) * ((2 ^ k : ℂ) * (2 * (2 ^ k : ℂ))⁻¹)) •
          ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ •
            ∑ h : Fin 2, (flowSign h : ℂ) •
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ 2, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card (TC.Dat k)),
          hcd, Nat.cast_ofNat, smul_smul, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [smul_smul, smul_smul]; congr 1; ring
    _ = ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
            ((gate2 θ.G h)ᴴ * (∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, B v₁ v₂ • Matrix.single v₁ v₂ 1) *
              gate2 θ.G h) := by
        rw [hcancel, one_smul]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          LCTableVAux.coreOp_sum_right, TC.Sectors.coreOp_smul_right, Finset.smul_sum]
        calc ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, ∑ h : Fin 2,
              B v₁ v₂ • ((flowSign h : ℂ) •
                S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                  ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h))
            = ∑ v₁ : TC.Dat k, ∑ h : Fin 2, ∑ v₂ : TC.Dat k,
              (flowSign h : ℂ) • (B v₁ v₂ •
                S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                  ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h)) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
          _ = ∑ h : Fin 2, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
              (flowSign h : ℂ) • (B v₁ v₂ •
                S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                  ((gate2 θ.G h)ᴴ * Matrix.single v₁ v₂ 1 * gate2 θ.G h)) :=
              Finset.sum_comm
    _ = ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
            ((gate2 θ.G h)ᴴ * B * gate2 θ.G h) := by
        refine Finset.sum_congr rfl fun h _ => congrArg _ (congrArg (S.coreOp _ _) ?_)
        have hBsum : (∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            B v₁ v₂ • Matrix.single v₁ v₂ (1 : ℂ)) = B := by
          ext i j
          simpa [Matrix.sum_apply, Matrix.single_apply] using
            congrFun (congrFun (LCTableVAux.sum_single_smul_eq B) i) j
        rw [hBsum]

set_option maxHeartbeats 800000 in
/-- **Slot-`t` compression form of `i L_*(θ)`** (shared by `LCTableV` Case 3 and `LCTableG` Case 4):
cancelling backwards to slot `t` turns `Complex.I * W.Lstarθ θ` into a sum of `rotGen S .one G† Lᵀ`
insertions paired with `prefixSL W s L` on the prefix history `v(t)`. -/
theorem I_mul_Lstarθ_eq {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    Complex.I * W.Lstarθ θ =
      ∑ s ∈ slotsA P,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
            star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
              ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L) *
                liftData P (Ref k) (Lab2 k) (Lab2 k)
                  (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
                history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  unfold WeightData.Lstarθ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨htpat, hst⟩ := ht
  have hexpand :
      W.compressRefEnvSet (slotsLE P.L s) (fun r =>
          (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (W.Est s t r))) =
        (4 ^ k : ℂ)⁻¹ • ∑ L : PIdx k,
          prefixSL W s L * regOp t ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).op (pauli L)ᵀ) := by
    have hinner : ∀ r : Fin P.L → W.Sm,
        (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (W.Est s t r)) =
          (4 ^ k : ℂ)⁻¹ • ∑ L : PIdx k,
            ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                envToRefEnv (W.Ds s r (pauli L)))) *
              regOp t ((TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).op (pauli L)ᵀ) := by
      intro r
      rw [W.E_expand (Fin.ne_of_lt hst) r, envToRefEnv_smul, envToRefEnv_sum,
        Matrix.mul_smul, Matrix.mul_sum, smul_comm (2 : ℂ) (4 ^ k : ℂ)⁻¹]
      congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [envToRefEnv_mul (W.Ds s r (pauli L)), ← wtRefEnvRegs_op1_slotOut, wtRefEnvRegs,
        refEnv_op1_slotOut_eq_regOp, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hinner]
    rw [LCTableVAux.compressRefEnvSet_smul_sum]
    congr 1; refine Finset.sum_congr rfl fun L _ => ?_
    simp only [prefixSL, WeightData.compressRefEnvSet, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsamp_lt : SuppLT (t : ℕ) (envToRefEnv (W.sampEnvSet (slotsLE P.L s) r)) :=
      suppLT_sampEnvSet W (fun j hj => by
        simp only [slotsLE, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact lt_of_le_of_lt hj hst) r
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      (LCTableVAux.commute_suppLT_regOp hsamp_lt _).eq.symm]
    simp only [Matrix.mul_assoc]
  rw [hexpand, outRefOp_refZh'_eq_lift P, ← lift_mul, Matrix.mul_smul, Matrix.mul_sum,
    lift_smul, LCTableVAux.lift_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum, ← mul_assoc, mul_comm Complex.I (4 ^ k : ℂ)⁻¹, mul_assoc,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun L _ => ?_
  set Z := refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L
  set Q := (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).op (pauli L)ᵀ
  have hZ : SuppLT (t : ℕ) Z :=
    ((suppLT_zero_kron_one P _).mono (Nat.zero_le _)).mul ((suppLE_prefixSL W s L).mono hst)
  have hZQ : SuppLT ((t : ℕ) + 1) (Z * regOp t Q) :=
    hZ.suppLE.mul (suppLE_regOp t Q)
  set ins := insAt P t (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t *
    liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh))
  have hkeep : KeepsBlank P t (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t *
      liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh)) := fun x hx j hj => by
    have h1 : BlankFrom P t (liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh) *ᵥ x) := by
      intro l hl
      rw [Matrix.mulVec_mulVec, ← LCTableVAux.liftData_mul_blankProj, ← Matrix.mulVec_mulVec, hx l hl]
    have h2 := keepsBlank_slotOp P (boxA2 S p 0 0 0 θ) (boxB2 S θ) t _ h1 j hj
    simpa only [Matrix.mulVec_mulVec] using h2
  have hcancel := cancel_backwards P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB hZQ
    (ins₁ := fun _ => none) (ins₂ := ins)
    (fun _ _ => rfl)
    (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)
    (insLocal_insAt P hkeep)
    (basisInput S false) (basisInput S false)
  rw [WeightData.vFirst, WeightData.zetaVec, ← Matrix.mul_assoc, ← runWith_none, hcancel,
    runHist_none, history_succ P _ _ _ t.isLt, runHist_succ P _ _ _ _ t.isLt]
  have hcongr : runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ) ins (basisInput S false) (t : ℕ) =
      history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ) :=
    (runHist_congr P _ _ (basisInput S false) fun j hj => insAt_of_ne P (Fin.ne_of_lt hj) _).trans
      (runHist_none P _ _ _ _)
  have hins : insOps P (boxA2 S p 0 0 0 θ) (boxB2 S θ) ins t =
      slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t *
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh) := by
    simp [insOps, ins, insAt_self]
  rw [hcongr, hins]
  set vt := history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)
  set Mt := midOp P (Ref k) (Lab2 k) (Lab2 k) t
  set St := slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t
  set P1Z := liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .one * S.Zh)
  have hmid_eq :
      star (Mt *ᵥ (St *ᵥ vt)) ⬝ᵥ (liftRun P (Z * regOp t Q) *ᵥ (Mt *ᵥ ((St * P1Z) *ᵥ vt))) =
      star vt ⬝ᵥ ((Stᴴ * liftRun P (Z * regOp t Q) * St * P1Z) *ᵥ vt) := by
    rw [LCTableVAux.inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
      LCTableVAux.inner_mulVec_conj, ← Matrix.mul_assoc]
  rw [hmid_eq]
  have hcomp : Stᴴ * liftRun P (Z * regOp t Q) * St * P1Z =
      liftRun P Z * liftData P (Ref k) (Lab2 k) (Lab2 k)
        ((boxB2 S θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Lab2.vField.op (pauli L)ᵀ) * boxB2 S θ *
          (S.pathProj .one * S.Zh)) *
        blankProj P (Ref k) (Lab2 k) (Lab2 k) t := by
    rw [slot_compression P _ _ hZ Q _ _,
      slotBox_compress_of_true P _ _ htpat _ _ 1 Q,
      LCTableVAux.outField_op_submatrix_inr]
    calc (liftRun P Z * liftData P (Ref k) (Lab2 k) (Lab2 k)
            ((boxB2 S θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Lab2.vField.op (pauli L)ᵀ) * boxB2 S θ) *
          blankProj P (Ref k) (Lab2 k) (Lab2 k) t) * P1Z
        = liftRun P Z * liftData P (Ref k) (Lab2 k) (Lab2 k)
            ((boxB2 S θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Lab2.vField.op (pauli L)ᵀ) * boxB2 S θ) *
          (P1Z * blankProj P (Ref k) (Lab2 k) (Lab2 k) t) := by
          rw [Matrix.mul_assoc, ← LCTableVAux.liftData_mul_blankProj]
      _ = _ := by
          dsimp only [P1Z]
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (liftRun P Z), liftData_mul]
  rw [hcomp, boxB2_compress_vField_mul_pathOne_Zh, ← Matrix.mulVec_mulVec,
    blankProj_mulVec_history P _ _ _ le_rfl]
  rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← Matrix.mul_smul]
  have hrot : Complex.I • liftData P (Ref k) (Lab2 k) (Lab2 k)
      (∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
          ((gate2 θ.G h)ᴴ * (pauli L)ᵀ * gate2 θ.G h)) =
      liftData P (Ref k) (Lab2 k) (Lab2 k)
        (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) := by
    simp only [liftData, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    congr 1; simp only [rotGen, Finset.smul_sum, smul_smul, Matrix.conjTranspose_conjTranspose]
  rw [hrot]

end LstarBridge

/-! ### Case 3 (`tableV_same`) and the total `V`-circuit term (`tableV_circuit`) -/

section Case3

variable {k D : ℕ}

/-- **Same-slot `V`-compression and `u`-calibration at `B`-slot `t`**: summing over `H ≠ 0`
collapses `y_t · 𝒰_t(Hᵀ) · Lᵀ_{v_t}` against `∂_{V, H} S_t` to `κ · (rotGen S 1 G† Lᵀ) ·
blankProj t`, including for transferred-inverse weights `W.Ui t r` (`W.calib_u_eq`). -/
theorem slot_compress_V_calib {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {t : Fin P.L} (ht : P.pattern t = true) (r : Fin P.L → W.Sm)
    (L : PIdx k) (θ : Theta2 k) :
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ *
        liftRun P (envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
          (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)) *
        slotOp P (Ref k) 0 (dVB_v S H θ) t =
      (1 - (4 ^ k : ℂ)⁻¹) •
        (liftData P (Ref k) (Lab2 k) (Lab2 k)
          (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
          blankProj P (Ref k) (Lab2 k) (Lab2 k) t) := by
  let VA := boxA2 S p 0 0 0 θ
  let VB := boxB2 S θ
  let K := P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t
  have hK_inr : ∀ a : Lab2 k, K (Sum.inr a) = branchB2 S θ a := fun a => by
    simp only [K, TC.Protocol.slotKraus, ht, TC.Protocol.boxKraus_true_inr, VB, krausOf_boxB2]
  have hK_inl : ∀ a : Lab2 k, K (Sum.inl a) = 0 := fun a => by
    simp only [K, TC.Protocol.slotKraus, ht, TC.Protocol.boxKraus_true_inl]
  let KH (H : PIdx k) := P.slotKraus (TC.krausOf (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ))
    (TC.krausOf (dVB_v S H θ)) t
  have hKH_inr : ∀ H a, KH H (Sum.inr a) = TC.krausOf (dVB_v S H θ) a := fun H a => by
    simp only [KH, TC.Protocol.slotKraus, ht, TC.Protocol.boxKraus_true_inr]
  have hKH_inl : ∀ H a, KH H (Sum.inl a) = 0 := fun H a => by
    simp only [KH, TC.Protocol.slotKraus, ht, TC.Protocol.boxKraus_true_inl]
  have htmask : boxMask P t t = true := by simp [boxMask]
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  have hrhs :
      ((1 - (4 ^ k : ℂ)⁻¹) •
        (liftData P (Ref k) (Lab2 k) (Lab2 k)
          (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
          blankProj P (Ref k) (Lab2 k) (Lab2 k) t))
        ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none then
        ((1 - (4 ^ k : ℂ)⁻¹) * (if κ₁ = κ₂ then 1 else 0)) *
          rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ x₁ x₂
      else 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, blankProj, Matrix.mul_diagonal,
      liftData, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hc : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none
    · rw [if_pos hc]
      by_cases hκ : κ₁ = κ₂
      · subst hκ; simp [hc.1, hc.2.1, hc.2.2.1]
      · simp [hc.1, hc.2.1, hκ]
    · rw [if_neg hc]
      by_cases hκ : κ₁ = κ₂
      · subst hκ
        by_cases hmr : m₁ = m₂ ∧ r₁ = r₂
        · have hne : κ₁ t ≠ none := fun h => hc ⟨hmr.1, hmr.2, h, h⟩
          simp [hne]
        · by_cases hm : m₁ = m₂
          · have hr : r₁ ≠ r₂ := fun h => hmr ⟨hm, h⟩; simp [hr]
          · simp [hm]
      · simp [hκ]
  rw [hrhs]
  have hterm : ∀ H : PIdx k,
      (((slotOp P (Ref k) VA VB t)ᴴ *
        liftRun P (envToRefEnv ((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
          (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))) *
        slotOp P (Ref k) 0 (dVB_v S H θ) t) : CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k)))
        ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none then
        ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
          (((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
            (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))
            (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂))) *
            ((K l₁)ᴴ * KH H l₂) x₁ x₂
      else 0 := by
    intro H
    set M := wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ * (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ
    have hsum_om : ∀ f : Omega P (Ref k) (Lab2 k) (Lab2 k) → ℂ,
        ∑ ω : Omega P (Ref k) (Lab2 k) (Lab2 k), f ω =
        ∑ x : Fin D, ∑ m : P.Mem, ∑ r : Ref k, ∑ κ : Env2 P.L k, f ((x, m), r, κ) := by
      intro f
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
      exact Fintype.sum_prod_type _
    rw [Matrix.mul_apply, hsum_om]
    have hsplit : ∀ (x' : Fin D) (m' : P.Mem) (r' : Ref k) (κ' : Env2 P.L k),
        ((slotOp P (Ref k) VA VB t)ᴴ * liftRun P (envToRefEnv M)) ((x₁, m₁), r₁, κ₁) ((x', m'), r', κ') *
          slotOp P (Ref k) 0 (dVB_v S H θ) t ((x', m'), r', κ') ((x₂, m₂), r₂, κ₂) =
        (∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : Ref k, ∑ κ'' : Env2 P.L k,
            star (if m'' = m₁ ∧ r'' = r₁ ∧ Function.update κ'' t none = κ₁
              then (κ'' t).elim 0 fun l => K l x'' x₁ else 0) *
              (if (x'', m'') = (x', m') then (if r'' = r' then (1 : ℂ) else 0) * M κ'' κ' else 0)) *
          (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂
            then (κ' t).elim 0 fun l => KH H l x' x₂ else 0) := by
      intro x' m' r' κ'
      rw [Matrix.mul_apply, hsum_om]
      simp only [Matrix.conjTranspose_apply, slotOp_apply, liftRun_apply,
        envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, K, KH]
    simp_rw [hsplit]
    have hinner : ∀ (x' : Fin D) (m' : P.Mem) (r' : Ref k) (κ' : Env2 P.L k),
        (∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ r'' : Ref k, ∑ κ'' : Env2 P.L k,
            star (if m'' = m₁ ∧ r'' = r₁ ∧ Function.update κ'' t none = κ₁
              then (κ'' t).elim 0 fun l => K l x'' x₁ else 0) *
              (if (x'', m'') = (x', m') then (if r'' = r' then (1 : ℂ) else 0) * M κ'' κ' else 0)) *
          (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂
            then (κ' t).elim 0 fun l => KH H l x' x₂ else 0) =
        if m' = m₁ ∧ m' = m₂ ∧ r' = r₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none then
          ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
            if κ' = Function.update κ₂ t (some l₂) then
              M (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂)) *
                (star (K l₁ x' x₁) * KH H l₂ x' x₂)
            else 0
        else 0 := by
      intro x' m' r' κ'
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · rw [Finset.sum_eq_single r₁]
          · simp only [↓reduceIte]
            by_cases hc : m' = m₁ ∧ m' = m₂ ∧ r' = r₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none
            · obtain ⟨hm₁, hm₂, hr₂, hrr, hκ₁, hκ₂⟩ := hc
              have hm12 : m₁ = m₂ := hm₁.symm.trans hm₂
              simp only [hm₁, hm12, hr₂, hrr, hκ₁, hκ₂, true_and, and_self, ↓reduceIte, one_mul]
              by_cases hu' : Function.update κ' t none = κ₂
              · simp only [hu', ↓reduceIte]
                cases hct : κ' t with
                | none =>
                  simp only [Option.elim_none, mul_zero]
                  refine (Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_).symm
                  have hκne : κ' ≠ Function.update κ₂ t (some l₂) := fun h => by
                    have := congrFun h t; simp [hct] at this
                  simp [hκne]
                | some l₂ =>
                  have hκeq : κ' = Function.update κ₂ t (some l₂) := by
                    funext j; by_cases hjt : j = t
                    · subst hjt; simp [hct]
                    · simpa [Function.update_of_ne hjt] using congrFun hu' j
                  subst hκeq
                  have hsc : ∀ l₂' : Lab2 k ⊕ Lab2 k,
                      (∑ l₁ : Lab2 k ⊕ Lab2 k,
                        if Function.update κ₂ t (some l₂) = Function.update κ₂ t (some l₂') then
                          M (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂')) *
                            (star (K l₁ x' x₁) * KH H l₂' x' x₂)
                        else 0) =
                      if l₂' = l₂ then
                        ∑ l₁ : Lab2 k ⊕ Lab2 k,
                          M (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂)) *
                            (star (K l₁ x' x₁) * KH H l₂ x' x₂)
                      else 0 := by
                    intro l₂'; by_cases hl : l₂' = l₂
                    · subst hl; simp
                    · rw [if_neg hl]; refine Finset.sum_eq_zero fun l₁ _ => ?_
                      have hne' : Function.update κ₂ t (some l₂) ≠ Function.update κ₂ t (some l₂') :=
                        fun h => hl (Option.some.inj (by simpa using congrFun h t)).symm
                      simp [hne']
                  rw [Finset.sum_mul, Finset.sum_comm]
                  simp only [hsc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                    Option.elim_some]
                  have hlhs :
                      ∑ κ'' : Env2 P.L k,
                        star (if Function.update κ'' t none = κ₁
                          then (κ'' t).elim 0 fun l => K l x' x₁ else 0) *
                          M κ'' (Function.update κ₂ t (some l₂)) * KH H l₂ x' x₂ =
                      ∑ o : Option (Lab2 k ⊕ Lab2 k),
                        star (o.elim 0 fun l => K l x' x₁) *
                          M (Function.update κ₁ t o) (Function.update κ₂ t (some l₂)) *
                          KH H l₂ x' x₂ := by
                    refine (Fintype.sum_of_injective (Function.update κ₁ t)
                      (fun o₁ o₂ h => by simpa using congrFun h t) _ _ (fun κ'' hκ'' => ?_)
                      (fun o => ?_)).symm
                    · have hu : Function.update κ'' t none ≠ κ₁ := fun hu => hκ'' ⟨κ'' t, funext fun j => by
                        by_cases hjt : j = t
                        · subst hjt; simp
                        · simpa [Function.update_of_ne hjt] using (congrFun hu j).symm⟩
                      simp [hu]
                    · simp [Function.update_idem, hκ₁]
                  rw [hlhs, Fintype.sum_option]
                  simp only [Option.elim_none, star_zero, zero_mul, zero_add, Option.elim_some]
                  exact Finset.sum_congr rfl fun l₁ _ => by ring
              · simp only [hu', ↓reduceIte, mul_zero]
                refine (Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_).symm
                have hκne : κ' ≠ Function.update κ₂ t (some l₂) := fun h =>
                  hu' (by rw [h]; simp [Function.update_idem, hκ₂])
                simp [hκne]
            · rw [if_neg hc]
              by_cases hrest : m' = m₁ ∧ m' = m₂ ∧ r' = r₂ ∧ r₁ = r₂
              · obtain ⟨hm₁, hm₂, hr₂, hrr⟩ := hrest
                rw [hm₁, hr₂, hrr]
                by_cases hκ₁ : κ₁ t = none
                · have hκ₂ : κ₂ t ≠ none := fun h => hc ⟨hm₁, hm₂, hr₂, hrr, hκ₁, h⟩
                  have hu' : Function.update κ' t none ≠ κ₂ := fun h => hκ₂ (by rw [← h]; simp)
                  simp [hu']
                · have hz : ∀ κ'' : Env2 P.L k, Function.update κ'' t none ≠ κ₁ := fun κ'' h =>
                    hκ₁ (by rw [← h]; simp)
                  simp [hz]
              · by_cases hm₁ : m' = m₁
                · by_cases hm₂r : m' = m₂ ∧ r' = r₂
                  · have hrr : r₁ ≠ r₂ := fun h => hrest ⟨hm₁, hm₂r.1, hm₂r.2, h⟩
                    have : r₁ ≠ r' := fun h => hrr (h.trans hm₂r.2)
                    simp [this]
                  · have : ¬(m' = m₂ ∧ r' = r₂ ∧ Function.update κ' t none = κ₂) :=
                      fun ⟨h1, h2, _⟩ => hm₂r ⟨h1, h2⟩
                    simp [this]
                · simp [hm₁]
          · intro r'' _ hr''; exact Finset.sum_eq_zero fun κ'' _ => by simp [hr'']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m'' _ hm''
          exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by simp [hm'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x'' _ hx''
        exact Finset.sum_eq_zero fun m'' _ => Finset.sum_eq_zero fun r'' _ =>
          Finset.sum_eq_zero fun κ'' _ => by simp [hx'']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hc : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none
    · obtain ⟨hm, hrr, hκ₁, hκ₂⟩ := hc
      subst hm; subst hrr
      rw [if_pos ⟨rfl, rfl, hκ₁, hκ₂⟩]
      have hcol : ∀ x' : Fin D,
          ∑ m' : P.Mem, ∑ r' : Ref k, ∑ κ' : Env2 P.L k,
            (if m' = m₁ ∧ m' = m₁ ∧ r' = r₁ ∧ r₁ = r₁ ∧ κ₁ t = none ∧ κ₂ t = none then
              ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
                if κ' = Function.update κ₂ t (some l₂) then
                  M (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂)) *
                    (star (K l₁ x' x₁) * KH H l₂ x' x₂)
                else 0
            else 0) =
          ∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
            M (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂)) *
              (star (K l₁ x' x₁) * KH H l₂ x' x₂) := by
        intro x'; rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₁]
          · simp only [hκ₁, hκ₂, and_self, ↓reduceIte]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₂ _ => by simp
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m' _ hm'; simp [hm']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun x' _ => hcol x']
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₂ _ => ?_
      simp only [← Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
      rw [if_neg]; rintro ⟨hm₁, hm₂, _, hrr, hκ₁, hκ₂⟩
      exact hc ⟨hm₁.symm.trans hm₂, hrr, hκ₁, hκ₂⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun H _ => by
    change (((slotOp P (Ref k) VA VB t)ᴴ *
      liftRun P (envToRefEnv ((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
        (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))) *
      slotOp P (Ref k) 0 (dVB_v S H θ) t) : CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k))) _ _ = _
    exact hterm H]
  by_cases hc : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ t = none ∧ κ₂ t = none
  · rw [if_pos hc]
    have ⟨hm, hrr, hκ₁, hκ₂⟩ := hc
    -- Evaluate the (l₁, l₂) sum for each H
    let cH (H : PIdx k) (u u' : TC.Dat k) : ℂ :=
      W.Ui t r (pauli H)ᵀ
        (Function.update κ₁ t (some (Sum.inr (.ord 0 u 0))))
        (Function.update κ₂ t (some (Sum.inr (.ord 0 u' 0))))
    have hsumH : ∀ H : PIdx k,
        (∑ l₁ : Lab2 k ⊕ Lab2 k, ∑ l₂ : Lab2 k ⊕ Lab2 k,
          (((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
            (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))
            (Function.update κ₁ t (some l₁)) (Function.update κ₂ t (some l₂))) *
            ((K l₁)ᴴ * KH H l₂) x₁ x₂) =
        ((2 ^ k : ℂ)⁻¹ * ∑ u : TC.Dat k, ∑ u' : TC.Dat k, cH H u u' * pauli H u u') *
          rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ x₁ x₂ := by
      intro H
      have hUi := W.Ui_uSupp t r (pauli H)ᵀ
      rw [Fintype.sum_sum_type]
      simp only [hK_inl, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add]
      have hcol2 : ∀ a₁ : Lab2 k,
          (∑ l₂ : Lab2 k ⊕ Lab2 k,
            (((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
              (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))
              (Function.update κ₁ t (some (Sum.inr a₁))) (Function.update κ₂ t (some l₂))) *
              ((K (Sum.inr a₁))ᴴ * KH H l₂) x₁ x₂) =
          ∑ a₂ : Lab2 k,
            (((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
              (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))
              (Function.update κ₁ t (some (Sum.inr a₁))) (Function.update κ₂ t (some (Sum.inr a₂)))) *
              ((branchB2 S θ a₁)ᴴ * TC.krausOf (dVB_v S H θ) a₂) x₁ x₂ := by
        intro a₁; rw [Fintype.sum_sum_type]
        simp only [hKH_inl, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, hK_inr, hKH_inr]
      simp_rw [hcol2]
      have hMval : ∀ (a₁ a₂ : Lab2 k),
          (((wtOrdSignEnv (L := P.L) (k := k) t * W.Ui t r (pauli H)ᵀ *
            (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) : CMatrix (Env2 P.L k))
            (Function.update κ₁ t (some (Sum.inr a₁))) (Function.update κ₂ t (some (Sum.inr a₂)))) *
            ((branchB2 S θ a₁)ᴴ * TC.krausOf (dVB_v S H θ) a₂) x₁ x₂ =
          match a₁, a₂ with
          | .ord f u v, .ord f' u' v' =>
            if f = f' then
              ((flowSign f : ℂ) * cH H u u' * (pauli L)ᵀ v v') *
                (((2 * 2 ^ k : ℂ)⁻¹ * pauli H u u') *
                  (∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
                    S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                      ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂)
            else 0
          | _, _ => 0 := by
        intro a₁ a₂
        cases a₁ with
        | ord f u v =>
          cases a₂ with
          | ord f' u' v' =>
            rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Function.update κ₁ t (some (Sum.inr (.ord f u v))))]
            · simp only [wtOrdSignEnv_eq_diag, wtEnvReg_diagonal_apply, ↓reduceIte,
                Function.update_self, Function.comp_apply, ordSignKey, wtOrdPart, Option.map_some]
              rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update κ₂ t (some (Sum.inr (.ord f' u' v))))]
              · have hop : ((wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)
                    (Function.update κ₂ t (some (Sum.inr (.ord f' u' v))))
                    (Function.update κ₂ t (some (Sum.inr (.ord f' u' v')))) = (pauli L)ᵀ v v' := by
                  show (TC.slotOutLens t).op (pauli L)ᵀ _ _ = _
                  rw [TC.Lens.op_apply, TC.Lens.link,
                    LCTableVAux.slotOutLens_get_ord, LCTableVAux.slotOutLens_get_ord]
                  dsimp only
                  rw [LCTableVAux.slotOutLens_set_ord]
                  simp
                rw [hop]
                by_cases hff : f = f'
                · subst hff
                  rw [if_pos rfl]
                  have hdep : W.Ui t r (pauli H)ᵀ
                      (Function.update κ₁ t (some (Sum.inr (.ord f u v))))
                      (Function.update κ₂ t (some (Sum.inr (.ord f u' v)))) = cH H u u' := by
                    by_cases hpres :
                        (∀ j : Fin P.L, boxMask P t j = false → κ₁ j = κ₂ j) ∧
                        (∀ j : Fin P.L, boxMask P t j = true → j ≠ t → uSkel (κ₁ j) = uSkel (κ₂ j))
                    · exact hUi.dependsOnlyU _ _ _ _
                        (fun j hj => by
                          have hjt : j ≠ t := fun h => by subst h; simp [htmask] at hj
                          simp [Function.update_of_ne hjt, hpres.1 j hj])
                        (fun j hj => by
                          by_cases hjt : j = t
                          · subst hjt; simp [uSkel, uVal]
                          · simp [Function.update_of_ne hjt, hpres.2 j hj hjt])
                    · have hz1 : W.Ui t r (pauli H)ᵀ
                          (Function.update κ₁ t (some (Sum.inr (.ord f u v))))
                          (Function.update κ₂ t (some (Sum.inr (.ord f u' v)))) = 0 := by
                        by_contra hx; apply hpres
                        have hp := hUi.preserve _ _ hx
                        exact ⟨fun j hj => by
                          have hjt : j ≠ t := fun h => by subst h; simp [htmask] at hj
                          simpa [Function.update_of_ne hjt] using hp.1 j hj,
                          fun j hj hjt => by
                          simpa [Function.update_of_ne hjt] using hp.2 j hj⟩
                      have hz2 : cH H u u' = 0 := by
                        by_contra hx; apply hpres
                        have hp := hUi.preserve _ _ hx
                        exact ⟨fun j hj => by
                          have hjt : j ≠ t := fun h => by subst h; simp [htmask] at hj
                          simpa [Function.update_of_ne hjt] using hp.1 j hj,
                          fun j hj hjt => by
                          simpa [Function.update_of_ne hjt] using hp.2 j hj⟩
                      rw [hz1, hz2]
                  rw [hdep, branchB2_conjTranspose_mul_dVB_v_ord]
                  have hadd : ∀ h : Fin 2, h + f + f = h := fun h => by fin_cases h <;> fin_cases f <;> decide
                  simp_rw [hadd]
                  simp only [Matrix.smul_apply, smul_eq_mul]
                  ring
                · rw [if_neg hff]
                  have hz : W.Ui t r (pauli H)ᵀ
                      (Function.update κ₁ t (some (Sum.inr (.ord f u v))))
                      (Function.update κ₂ t (some (Sum.inr (.ord f' u' v)))) = 0 := by
                    by_contra hx
                    have hp := (hUi.preserve _ _ hx).2 t htmask
                    simp [uSkel] at hp
                    exact hff hp
                  simp [hz]
              · intro κ' _ hne
                by_cases hx : W.Ui t r (pauli H)ᵀ (Function.update κ₁ t (some (Sum.inr (.ord f u v)))) κ' = 0
                · simp [hx]
                · by_cases ho : ((wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) κ'
                    (Function.update κ₂ t (some (Sum.inr (.ord f' u' v')))) = 0
                  · simp [ho]
                  · exfalso; apply hne
                    have ho' := ho
                    change (TC.slotOutLens t).op (pauli L)ᵀ _ _ ≠ 0 at ho'
                    rw [TC.Lens.op_apply] at ho'
                    cases hl : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).link κ'
                      (Function.update κ₂ t (some (Sum.inr (.ord f' u' v')))) with
                    | none => simp [hl] at ho'
                    | some q =>
                      have hset := ((TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful t)).mp hl).2
                      have hget := ((TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful t)).mp hl).1
                      have hκ' : κ' = Function.update κ₂ t (some (Sum.inr (.ord f' u' q.1))) := by
                        have hset' : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).set
                            (Function.update κ₂ t (some (Sum.inr (.ord f' u' v')))) q.1 = κ' := by
                          rw [← hset, (TC.slotOutLens_lawful t).set_set,
                            (TC.slotOutLens_lawful t).set_get _ _ hget]
                        simpa [TC.slotOutLens, TC.Lens.pi, TC.HasData.outField, Lab2.vField,
                          Function.update_idem] using hset'.symm
                      have hp := (hUi.preserve _ _ hx).2 t htmask
                      rw [hκ'] at hp
                      simp only [Function.update_self, uSkel] at hp
                      injection hp with hp1; injection hp1 with hp2; injection hp2 with _ _ hv
                      rw [hκ', hv]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro κ' _ hne
              simp [wtOrdSignEnv_eq_diag, wtEnvReg_diagonal_apply, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          | mark _ _ _ => rw [krausOf_dVB_v_of_not_ord S H θ rfl]; simp
          | bot => rw [krausOf_dVB_v_of_not_ord S H θ rfl]; simp
          | unused => rw [krausOf_dVB_v_of_not_ord S H θ rfl]; simp
        | mark _ _ _ =>
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp [wtOrdSignEnv_eq_diag, wtEnvReg_diagonal_apply, ordSignKey, wtOrdPart]
        | bot =>
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp [wtOrdSignEnv_eq_diag, wtEnvReg_diagonal_apply, ordSignKey, wtOrdPart]
        | unused =>
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp [wtOrdSignEnv_eq_diag, wtEnvReg_diagonal_apply, ordSignKey, wtOrdPart]
      simp_rw [hMval]
      rw [Lab2.sum_univ]; simp only [Finset.sum_const_zero, add_zero]
      have hcol3 : ∀ (f : Fin 2) (u v : TC.Dat k),
          ∑ a₂ : Lab2 k,
            (match Lab2.ord f u v, a₂ with
            | .ord f u v, .ord f' u' v' =>
              if f = f' then
                ((flowSign f : ℂ) * cH H u u' * (pauli L)ᵀ v v') *
                  (((2 * 2 ^ k : ℂ)⁻¹ * pauli H u u') *
                    (∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
                      S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                        ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂)
              else 0
            | _, _ => 0) =
          ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
            ((flowSign f : ℂ) * cH H u u' * (pauli L)ᵀ v v') *
              (((2 * 2 ^ k : ℂ)⁻¹ * pauli H u u') *
                (∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                    ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂) := by
        intro f u v; rw [Lab2.sum_univ]; simp only [Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single f]
        · simp
        · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hf'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol3]
      have hsign : ∀ (f : Fin 2) (v v' : TC.Dat k),
          (flowSign f : ℂ) *
            (∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂ =
          (∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
              ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂ := by
        intro f v v'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← mul_assoc (flowSign f : ℂ), ← mul_assoc (flowSign f : ℂ),
          mul_comm (flowSign f : ℂ) Complex.I, mul_assoc Complex.I,
          LCTableVAux.flowSign_mul_add h f]
      calc ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
            ((flowSign f : ℂ) * cH H u u' * (pauli L)ᵀ v v') *
              (((2 * 2 ^ k : ℂ)⁻¹ * pauli H u u') *
                (∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                    ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂)
          = ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ u' : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              (2 * 2 ^ k : ℂ)⁻¹ * (cH H u u' * pauli H u u') *
                ((pauli L)ᵀ v v' *
                  (∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
                    S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                      ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂) := by
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun v' _ => ?_
            rw [← hsign f v v']; ring
        _ = (2 : ℂ) * ((2 * 2 ^ k : ℂ)⁻¹ * ∑ u : TC.Dat k, ∑ u' : TC.Dat k, cH H u u' * pauli H u u') *
              (∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' *
                (∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                    ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, mul_assoc (2 : ℂ)]
            congr 1
            let aU (u u' : TC.Dat k) : ℂ := cH H u u' * pauli H u u'
            let gV (v v' : TC.Dat k) : ℂ := (pauli L)ᵀ v v' *
              (∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
                S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                  ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) x₁ x₂
            change ∑ u, ∑ u', ∑ v, ∑ v', (2 * 2 ^ k : ℂ)⁻¹ * aU u u' * gV v v' =
              ((2 * 2 ^ k : ℂ)⁻¹ * ∑ u, ∑ u', aU u u') * ∑ v, ∑ v', gV v v'
            rw [mul_assoc]
            simp_rw [mul_assoc (2 * 2 ^ k : ℂ)⁻¹, ← Finset.mul_sum]
            congr 1
            calc ∑ u, ∑ u', aU u u' * ∑ v, ∑ v', gV v v'
                = ∑ u, (∑ u', aU u u') * ∑ v, ∑ v', gV v v' :=
                  Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
              _ = (∑ u, ∑ u', aU u u') * ∑ v, ∑ v', gV v v' := (Finset.sum_mul _ _ _).symm
        _ = ((2 ^ k : ℂ)⁻¹ * ∑ u : TC.Dat k, ∑ u' : TC.Dat k, cH H u u' * pauli H u u') *
              rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ x₁ x₂ := by
            have h2cancel : (2 : ℂ) * (2 * (2 ^ k : ℂ))⁻¹ = (2 ^ k : ℂ)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
            rw [← mul_assoc (2 : ℂ), h2cancel]
            congr 1
            have hsum_v : ∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' •
                (∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                    ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) =
                rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ := by
              simp only [Finset.smul_sum, smul_comm ((pauli L)ᵀ _ _) _]
              rw [show ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ h : Fin 2,
                    (Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ v v' •
                      S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                        ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) =
                  ∑ h : Fin 2, (Complex.I * (flowSign h : ℂ)) •
                    S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                      ((gate2 θ.G h)ᴴ * (∑ v : TC.Dat k, ∑ v' : TC.Dat k,
                        (pauli L)ᵀ v v' • Matrix.single v v' 1) * gate2 θ.G h) by
                simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
                  LCTableVAux.coreOp_sum_right, TC.Sectors.coreOp_smul_right, Finset.smul_sum]
                calc ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ h : Fin 2,
                      (Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ v v' •
                        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                          ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h))
                    = ∑ v : TC.Dat k, ∑ h : Fin 2, ∑ v' : TC.Dat k,
                      (Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ v v' •
                        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                          ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ h : Fin 2, ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
                      (Complex.I * (flowSign h : ℂ)) • ((pauli L)ᵀ v v' •
                        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                          ((gate2 θ.G h)ᴴ * Matrix.single v v' 1 * gate2 θ.G h)) :=
                      Finset.sum_comm]
              rw [show (∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' • Matrix.single v v' 1) =
                  (pauli L)ᵀ from LCTableVAux.sum_single_smul_eq (pauli L)ᵀ]
              simp only [rotGen, Matrix.conjTranspose_conjTranspose]
            simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
              congrFun (congrFun hsum_v x₁) x₂
    rw [Finset.sum_congr rfl fun H _ => (if_pos hc).trans (hsumH H)]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    -- Match with W.calib_u_eq t r evaluated at (upd κ₁ t (some (inr (.ord 0 0 0))), upd κ₂ t (some (inr (.ord 0 0 0))))
    have hcal := congrFun (congrFun (W.calib_u_eq t r)
      (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0)))))
      (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0))))
    have hcal_rhs :
        ((1 - (4 ^ k : ℂ)⁻¹) • (wtEnvRegs P.L k).op1 (.slotIn t) (1 : CMatrix (TC.Dat k)))
          (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))))
          (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) =
        (1 - (4 ^ k : ℂ)⁻¹) * (if κ₁ = κ₂ then 1 else 0) := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      congr 1
      show (TC.slotInLens t).op (1 : CMatrix (TC.Dat k)) _ _ = _
      rw [TC.Lens.op_apply, TC.Lens.link,
        LCTableVAux.slotInLens_get_ord, LCTableVAux.slotInLens_get_ord]
      dsimp only
      rw [LCTableVAux.slotInLens_set_ord]
      have hiff : Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))) =
          Function.update κ₂ t (some (Sum.inr (.ord 0 0 0))) ↔ κ₁ = κ₂ := by
        constructor
        · intro h; funext j; by_cases hjt : j = t
          · subst hjt; rw [hκ₁, hκ₂]
          · simpa [Function.update_of_ne hjt] using congrFun h j
        · rintro rfl; rfl
      by_cases hκ : κ₁ = κ₂
      · rw [if_pos (hiff.mpr hκ), if_pos hκ]; simp
      · rw [if_neg (mt hiff.mp hκ), if_neg hκ]; simp
    have hcal_lhs : ∀ H : PIdx k,
        wtAvAt (wtEnvRegs P.L k) (.slotIn t)
          (W.Ui t r (pauli H)ᵀ * (wtEnvRegs P.L k).op1 (.slotIn t) (pauli H)ᵀ)
          (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))))
          (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) =
        (2 ^ k : ℂ)⁻¹ * ∑ u : TC.Dat k, ∑ u' : TC.Dat k, cH H u u' * pauli H u u' := by
      intro H
      set X := W.Ui t r (pauli H)ᵀ * (wtEnvRegs P.L k).op1 (.slotIn t) (pauli H)ᵀ
      simp only [wtAvAt, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have htail : ((1 - (wtEnvRegs P.L k).op1 (.slotIn t) 1) * X *
          (1 - (wtEnvRegs P.L k).op1 (.slotIn t) 1))
          (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))))
          (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) = 0 := by
        have hzero_l : ∀ κ', (1 - (wtEnvRegs P.L k).op1 (.slotIn t) 1)
            (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0)))) κ' = 0 := fun κ' => by
          simp only [Matrix.sub_apply, Matrix.one_apply]
          show _ - (TC.slotInLens t).op (1 : CMatrix (TC.Dat k)) _ _ = 0
          rw [TC.Lens.op_apply, TC.Lens.link]
          by_cases h : Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))) = κ'
          · subst h
            rw [if_pos rfl, LCTableVAux.slotInLens_get_ord]
            dsimp only
            rw [LCTableVAux.slotInLens_set_ord]
            simp
          · rw [if_neg h, zero_sub, neg_eq_zero]
            cases hl : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).get κ' with
            | none => rw [LCTableVAux.slotInLens_get_ord]; simp
            | some w =>
              rw [LCTableVAux.slotInLens_get_ord]
              dsimp only
              rw [LCTableVAux.slotInLens_set_ord]
              by_cases hs : Function.update κ₁ t (some (Sum.inr (.ord 0 w 0))) = κ'
              · rw [if_pos hs, Option.elim_some, Matrix.one_apply]
                by_cases hw : (0 : TC.Dat k) = w
                · subst hw; exact absurd hs h
                · exact if_neg hw
              · rw [if_neg hs, Option.elim_none]
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun κ'' _ => ?_
        rw [Finset.sum_eq_zero fun κ' _ => by rw [hzero_l κ', zero_mul], zero_mul]
      rw [htail, add_zero]
      congr 1
      have hterm_vw : ∀ a b : TC.Dat k,
          ((wtEnvRegs P.L k).op1 (.slotIn t) (Matrix.single a b 1) * X *
            (wtEnvRegs P.L k).op1 (.slotIn t) (Matrix.single b a 1))
            (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))))
            (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) =
          if a = 0 then
            X (Function.update κ₁ t (some (Sum.inr (.ord 0 b 0))))
              (Function.update κ₂ t (some (Sum.inr (.ord 0 b 0))))
          else 0 := by
        intro a b
        have hl : ∀ κ', ((wtEnvRegs P.L k).op1 (.slotIn t) (Matrix.single a b 1))
            (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0)))) κ' =
            if a = 0 ∧ κ' = Function.update κ₁ t (some (Sum.inr (.ord 0 b 0))) then 1 else 0 := by
          intro κ'
          show (TC.slotInLens t).op (Matrix.single a b 1) _ _ = _
          rw [TC.Lens.op_apply]
          cases hlk : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).link
              (Function.update κ₁ t (some (Sum.inr (.ord 0 0 0)))) κ' with
          | none =>
            simp only [Option.elim_none]
            rw [if_neg]; rintro ⟨rfl, rfl⟩
            have := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)
              (a := Function.update κ₁ t (some (Sum.inr (.ord 0 0 0))))
              (a' := Function.update κ₁ t (some (Sum.inr (.ord 0 b 0)))) (v := 0) (v' := b)).mpr
              ⟨LCTableVAux.slotInLens_get_ord t κ₁ 0 0 0,
               LCTableVAux.slotInLens_set_ord t κ₁ 0 0 0 b⟩
            rw [hlk] at this; simp at this
          | some q =>
            obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)).mp hlk
            have hq1 : q.1 = 0 := by
              rw [LCTableVAux.slotInLens_get_ord] at hg; exact Option.some.inj hg.symm
            have hκ' : κ' = Function.update κ₁ t (some (Sum.inr (.ord 0 q.2 0))) := by
              rw [LCTableVAux.slotInLens_set_ord] at hs; exact hs.symm
            simp only [Option.elim_some, Matrix.single_apply, hq1, hκ']
            by_cases hab : a = 0 ∧ b = q.2
            · obtain ⟨rfl, rfl⟩ := hab; simp
            · rw [if_neg (by simpa [eq_comm] using hab), if_neg]
              rintro ⟨rfl, heq⟩
              have : q.2 = b := by
                have := congrFun heq t; simp at this; exact this
              exact hab ⟨rfl, this.symm⟩
        have hr : ∀ κ', ((wtEnvRegs P.L k).op1 (.slotIn t) (Matrix.single b a 1))
            κ' (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) =
            if a = 0 ∧ κ' = Function.update κ₂ t (some (Sum.inr (.ord 0 b 0))) then 1 else 0 := by
          intro κ'
          show (TC.slotInLens t).op (Matrix.single b a 1) _ _ = _
          rw [TC.Lens.op_apply]
          cases hlk : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).link
              κ' (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) with
          | none =>
            simp only [Option.elim_none]
            rw [if_neg]; rintro ⟨rfl, rfl⟩
            have := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)
              (a := Function.update κ₂ t (some (Sum.inr (.ord 0 b 0))))
              (a' := Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) (v := b) (v' := 0)).mpr
              ⟨LCTableVAux.slotInLens_get_ord t κ₂ 0 b 0,
               LCTableVAux.slotInLens_set_ord t κ₂ 0 b 0 0⟩
            rw [hlk] at this; simp at this
          | some q =>
            obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)).mp hlk
            have hq2 : q.2 = 0 := by
              have hg' := (TC.slotInLens_lawful t).get_set κ' q.2
              rw [hs, hg, LCTableVAux.slotInLens_get_ord] at hg'
              exact Option.some.inj hg'.symm
            have hκ' : κ' = Function.update κ₂ t (some (Sum.inr (.ord 0 q.1 0))) := by
              have hs' : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).set
                  (Function.update κ₂ t (some (Sum.inr (.ord 0 0 0)))) q.1 = κ' := by
                rw [← hs, (TC.slotInLens_lawful t).set_set,
                  (TC.slotInLens_lawful t).set_get _ _ hg]
              rw [LCTableVAux.slotInLens_set_ord] at hs'; exact hs'.symm
            simp only [Option.elim_some, Matrix.single_apply, hq2, hκ']
            by_cases hab : a = 0 ∧ b = q.1
            · obtain ⟨rfl, rfl⟩ := hab; simp
            · rw [if_neg (by simpa [and_comm] using hab), if_neg]
              rintro ⟨rfl, heq⟩
              have : q.1 = b := by
                have := congrFun heq t; simp at this; exact this
              exact hab ⟨rfl, this.symm⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update κ₂ t (some (Sum.inr (.ord 0 b 0))))]
        · rw [hr, Matrix.mul_apply, Finset.sum_eq_single (Function.update κ₁ t (some (Sum.inr (.ord 0 b 0))))]
          · rw [hl]; by_cases ha : a = 0 <;> simp [ha]
          · intro κ' _ hne; rw [hl]; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro κ' _ hne; rw [hr]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm_vw]
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun u _ => ?_
        change (W.Ui t r (pauli H)ᵀ * (wtEnvRegs P.L k).op1 (.slotIn t) (pauli H)ᵀ) _ _ = _
        rw [Matrix.mul_apply]
        have hcolu : ∀ κ' : Env2 P.L k,
            ((wtEnvRegs P.L k).op1 (.slotIn t) (pauli H)ᵀ)
              κ' (Function.update κ₂ t (some (Sum.inr (.ord 0 u 0)))) =
            if ∃ u', κ' = Function.update κ₂ t (some (Sum.inr (.ord 0 u' 0))) then
              ((TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).get κ').elim 0 fun u' =>
                pauli H u u'
            else 0 := by
          intro κ'
          show (TC.slotInLens t).op (pauli H)ᵀ _ _ = _
          rw [TC.Lens.op_apply]
          cases hlk : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).link
              κ' (Function.update κ₂ t (some (Sum.inr (.ord 0 u 0)))) with
          | none =>
            simp only [Option.elim_none]
            rw [if_neg]; rintro ⟨u', rfl⟩
            have := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)
              (a := Function.update κ₂ t (some (Sum.inr (.ord 0 u' 0))))
              (a' := Function.update κ₂ t (some (Sum.inr (.ord 0 u 0)))) (v := u') (v' := u)).mpr
              ⟨LCTableVAux.slotInLens_get_ord t κ₂ 0 u' 0,
               LCTableVAux.slotInLens_set_ord t κ₂ 0 u' 0 u⟩
            rw [hlk] at this; simp at this
          | some q =>
            obtain ⟨hg, hs⟩ := (TC.Lens.link_eq_some_iff (TC.slotInLens_lawful t)).mp hlk
            have hq2 : q.2 = u := by
              have hg' := (TC.slotInLens_lawful t).get_set κ' q.2
              rw [hs, hg, LCTableVAux.slotInLens_get_ord] at hg'
              exact Option.some.inj hg'.symm
            have hκ' : κ' = Function.update κ₂ t (some (Sum.inr (.ord 0 q.1 0))) := by
              have hs' : (TC.slotInLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) t).set
                  (Function.update κ₂ t (some (Sum.inr (.ord 0 u 0)))) q.1 = κ' := by
                rw [← hs, (TC.slotInLens_lawful t).set_set,
                  (TC.slotInLens_lawful t).set_get _ _ hg]
              rw [LCTableVAux.slotInLens_set_ord] at hs'; exact hs'.symm
            rw [if_pos ⟨q.1, hκ'⟩, hg, Option.elim_some, Option.elim_some,
              Matrix.transpose_apply, hq2]
        refine (Fintype.sum_of_injective (fun u' => Function.update κ₂ t (some (Sum.inr (.ord 0 u' 0))))
          (fun u₁ u₂ h => by have := congrFun h t; simp at this; exact this) _ _
          (fun κ' hκ' => by rw [hcolu, if_neg (fun ⟨u', hu'⟩ => hκ' ⟨u', hu'.symm⟩), mul_zero])
          (fun u' => by
            rw [hcolu, if_pos ⟨u', rfl⟩, LCTableVAux.slotInLens_get_ord]
            rfl)).symm
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hcal_lhs, hcal_rhs] at hcal
    exact hcal
  · rw [if_neg hc, Finset.sum_eq_zero fun H _ => if_neg hc, mul_zero]

set_option maxHeartbeats 800000 in
/-- **C44, Case 3 (`tableV_same`)**: summing the same-slot `V`-insertion terms `(t' = t)` over
`H ≠ 0` and `t` yields `i κ L_*(θ)` with `κ = 1 - 1 / 4^k`. -/
theorem tableV_same {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ t : Fin P.L,
      star (W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
          dvVAt S p P H t θ) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Lstarθ θ := by
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  rw [Finset.sum_comm]
  have hrestrict :
      ∑ t : Fin P.L, ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
            dvVAt S p P H t θ) =
      ∑ t ∈ slotsB P, ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
            dvVAt S p P H t θ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
    have hfalse : P.pattern t = false := by
      simp only [slotsB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Bool.eq_false_iff.mpr ht
    exact Finset.sum_eq_zero fun H _ => by simp [dvVAt_of_pattern_false S p P H hfalse θ]
  rw [hrestrict]
  have hterm_t : ∀ t ∈ slotsB P,
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
            dvVAt S p P H t θ) =
      (1 - (4 ^ k : ℂ)⁻¹) *
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
            star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
              ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L) *
                liftData P (Ref k) (Lab2 k) (Lab2 k)
                  (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
                history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
    intro t htmem
    have ht : P.pattern t = true := (Finset.mem_filter.mp htmem).2
    let Ft := Finset.univ.filter fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t
    let Rt := Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ j ∉ slotsLT P.L t, r j = W.tails
    have hstep1 : ∀ H : PIdx k,
        star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BV H t)) *ᵥ
            dvVAt S p P H t θ) =
        ∑ r ∈ Rt, ∑ s ∈ Ft, (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, (4 ^ k : ℂ)⁻¹ *
          star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
            ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                  envToRefEnv (W.Ds s r (pauli L))))) *
              ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ *
                liftRun P (envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
                  (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)) *
                slotOp P (Ref k) 0 (dVB_v S H θ) t) *
              liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *ᵥ
              history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
      intro H
      rw [BV_eq_compress_lt W H ht, WeightData.compressRefEnvSet, outRefOp_refZh'_eq_lift P,
        ← lift_mul, Finset.mul_sum, LCTableVAux.lift_sum, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.sum_mul, Matrix.mul_sum, LCTableVAux.lift_sum, Matrix.sum_mulVec,
        dotProduct_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Ft, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [W.E_expand (Fin.ne_of_lt hs.2) r]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul,
        envToRefEnv_smul, envToRefEnv_sum, lift_smul, LCTableVAux.lift_sum,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
        dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      refine congrArg ((4 ^ k : ℂ)⁻¹ * ·) ?_
      rw [← mul_assoc (2 : ℂ), mul_comm (2 : ℂ) (4 ^ k : ℂ)⁻¹, mul_assoc]
      refine congrArg ((4 ^ k : ℂ)⁻¹ * ·) ?_
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← lift_smul]
      -- Rearrange operator inside lift P
      set samp := envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)
      set pre := (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
        envToRefEnv (W.Ds s r (pauli L)))
      set mid := envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
        (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)
      set Zl := refEnvZh' P k (Lab2 k) (Lab2 k) * sampᴴ * pre
      have hc_D_st : Commute (W.Ds s r (pauli L)) (wtOrdSignEnv t) := by
        rw [wtOrdSignEnv_eq_diag t]; exact (commute_ordKey_op1_slotOut t s _ _).symm
      have hc_D_U : Commute (W.Ds s r (pauli L)) (W.Ui t r (pauli H)ᵀ) :=
        ((W.Ui_uSupp t r _).commute_op1_slotOut s _).symm
      have hrearr :
          (2 : ℂ) • (refEnvZh' P k (Lab2 k) (Lab2 k) *
            (sampᴴ * (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
              envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
                (W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ))) * samp)) =
          Zl * mid * samp := by
        have hswap : wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
            (W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) =
          W.Ds s r (pauli L) *
            (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
              (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) := by
          calc wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
                (W.Ds s r (pauli L) * (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)
              = wtOrdSignEnv t * (W.Ui t r (pauli H)ᵀ * W.Ds s r (pauli L)) *
                (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ := by simp only [Matrix.mul_assoc]
            _ = (wtOrdSignEnv t * W.Ds s r (pauli L)) * W.Ui t r (pauli H)ᵀ *
                (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ := by
                rw [← hc_D_U.eq]; simp only [Matrix.mul_assoc]
            _ = W.Ds s r (pauli L) * (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
                (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ) := by
                rw [← hc_D_st.eq]; simp only [Matrix.mul_assoc]
        rw [hswap, envToRefEnv_mul (W.Ds s r (pauli L))]
        simp only [Zl, pre, mid, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hrearr]
      rw [show (2 : ℂ) • (refEnvZh' P k (Lab2 k) (Lab2 k) * sampᴴ *
            (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
              envToRefEnv (W.Ds s r (pauli L)))) = Zl by
          simp only [Zl, pre, Matrix.mul_smul]]
      -- Cancel backwards to t + 1
      have hsamp_lt : SuppLT (t : ℕ) samp := suppLT_sampEnvSet W (fun j hj => by
        simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj) r
      have hpre_lt : SuppLT (t : ℕ) pre := by
        refine SuppLT.smul ?_ _
        rw [envToRefEnv_mul]
        exact ((((suppLE_oEnv W s r).mul (suppLE_wtOrdSignEnv s)).mul (suppLE_Jref W s r)).mul
          (suppLE_Ds W s r (pauli L))).mono hs.2
      have hZl_lt : SuppLT (t : ℕ) Zl :=
        (((suppLT_zero_kron_one P _).mono (Nat.zero_le _)).mul hsamp_lt.conjTranspose).mul hpre_lt
      have hmid_le : SuppLE (t : ℕ) mid := by
        dsimp only [mid]
        rw [envToRefEnv_mul, envToRefEnv_mul]
        exact ((suppLE_wtOrdSignEnv t).mul (suppLE_Ui W t r (pauli H)ᵀ)).mul
          (suppLE_op1_slotOut t (pauli L)ᵀ)
      have htot_lt : SuppLT ((t : ℕ) + 1) (Zl * mid * samp) :=
        (hZl_lt.suppLE.mul hmid_le).mul hsamp_lt.suppLE
      set ins : Fin P.L → Option (CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k))) :=
        insAt P t (slotOp P (Ref k) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (dVB_v S H θ) t)
      have hcancel := cancel_backwards P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB htot_lt
        (ins₁ := fun _ => none) (ins₂ := ins)
        (fun _ _ => rfl)
        (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)
        (insLocal_insAt P (keepsBlank_slotOp P 0 (dVB_v S H θ) t))
        (basisInput S false) (basisInput S false)
      rw [show W.vFirst θ = runWith P _ _ (fun _ => none) _ from rfl,
        show dvVAt S p P H t θ = runWith P _ _ ins _ from rfl,
        hcancel, runHist_none, history_succ P _ _ _ t.isLt,
        runHist_succ P _ _ _ _ t.isLt]
      have hcongr : runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ) ins (basisInput S false) (t : ℕ) =
          history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ) :=
        (runHist_congr P _ _ (basisInput S false) fun j hj => insAt_of_ne P (Fin.ne_of_lt hj) _).trans
          (runHist_none P _ _ _ _)
      have hins : insOps P (boxA2 S p 0 0 0 θ) (boxB2 S θ) ins t =
          slotOp P (Ref k) 0 (dVB_v S H θ) t := by simp [insOps, ins, insAt_self]
      rw [hcongr, hins, LCTableVAux.inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
        LCTableVAux.inner_mulVec_conj]
      rw [liftRun_mul, liftRun_mul]
      congr 1; congr 1
      calc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ *
            (liftRun P Zl * liftRun P mid * liftRun P samp) *
            slotOp P (Ref k) 0 (dVB_v S H θ) t
          = ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P Zl) *
            liftRun P mid * (liftRun P samp * slotOp P (Ref k) 0 (dVB_v S H θ) t) := by
            simp only [Matrix.mul_assoc]
        _ = liftRun P Zl *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ * liftRun P mid *
              slotOp P (Ref k) 0 (dVB_v S H θ) t) * liftRun P samp := by
            rw [slotOp_conjTranspose_mul_liftRun P _ _ hZl_lt le_rfl,
              liftRun_mul_slotOp P _ _ hsamp_lt le_rfl]
            simp only [Matrix.mul_assoc]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    calc ∑ r ∈ Rt, ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ s ∈ Ft, (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
            (4 ^ k : ℂ)⁻¹ * _
        = ∑ s ∈ Ft, (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, ∑ r ∈ Rt,
            star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
              ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                  (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                  ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                    envToRefEnv (W.Ds s r (pauli L))))) *
                ((1 - (4 ^ k : ℂ)⁻¹) •
                  (liftData P (Ref k) (Lab2 k) (Lab2 k)
                    (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t)) *
                liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *ᵥ
                history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
          rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hpull : ∀ r ∈ Rt,
              ∑ H ∈ Finset.univ.erase (0 : PIdx k), (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, (4 ^ k : ℂ)⁻¹ *
                star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
                  ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                      (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                      ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                        envToRefEnv (W.Ds s r (pauli L))))) *
                    ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t)ᴴ *
                      liftRun P (envToRefEnv (wtOrdSignEnv t * W.Ui t r (pauli H)ᵀ *
                        (wtEnvRegs P.L k).op1 (.slotOut t) (pauli L)ᵀ)) *
                      slotOp P (Ref k) 0 (dVB_v S H θ) t) *
                    liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *ᵥ
                    history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) =
              (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
                star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
                  ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                      (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                      ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                        envToRefEnv (W.Ds s r (pauli L))))) *
                    ((1 - (4 ^ k : ℂ)⁻¹) •
                      (liftData P (Ref k) (Lab2 k) (Lab2 k)
                        (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
                        blankProj P (Ref k) (Lab2 k) (Lab2 k) t)) *
                    liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *ᵥ
                    history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
            intro r _
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun L _ => ?_
            have hcal := slot_compress_V_calib W ht r L θ
            rw [← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ← Matrix.sum_mul,
              ← Matrix.mul_sum, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec,
              ← Matrix.smul_mul, ← Matrix.mul_smul, hcal]
          calc ∑ r ∈ Rt, ∑ H ∈ Finset.univ.erase (0 : PIdx k), (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, _
              = ∑ r ∈ Rt, (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, _ := Finset.sum_congr rfl hpull
            _ = (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k, ∑ r ∈ Rt, _ := by
                rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 - (4 ^ k : ℂ)⁻¹) * ∑ s ∈ Ft, (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
            star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
              ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L) *
                liftData P (Ref k) (Lab2 k) (Lab2 k)
                  (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
                history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
          simp only [Ft, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [← mul_assoc, mul_comm (1 - (4 ^ k : ℂ)⁻¹) (4 ^ k : ℂ)⁻¹, mul_assoc]
          refine congrArg ((4 ^ k : ℂ)⁻¹ * ·) ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ => ?_
          have hcollapse_r :
              W.compressRefEnvSet (slotsLT P.L t) (fun r =>
                (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                  envToRefEnv (W.Ds s r (pauli L)))) = prefixSL W s L := by
            refine W.compressRefEnvSet_eq_of_subset
              (fun j hj => by
                simp only [slotsLE, slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact lt_of_le_of_lt hj hs.2)
              _
              (fun r r' hle _ => by
                have hsle : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j := fun j hj =>
                  hle j (by simp [slotsLE, Fin.le_def.mpr hj.le])
                rw [LCTableVAux.oEnv_congr W s (hle s (by simp [slotsLE])),
                  LCTableVAux.Jref_congr W s hsle,
                  LCTableVAux.Ds_congr W s hsle])
              (fun r j _ hjnot M => by
                have hge : (s : ℕ) + 1 ≤ (j : ℕ) := by
                  have hnotle : ¬(j : ℕ) ≤ s := fun h => hjnot (by simp [slotsLE, Fin.le_def.mpr h])
                  omega
                refine commute_wtEnvReg_of_suppLT ?_ hge M
                refine SuppLT.smul ?_ _; rw [envToRefEnv_mul]
                exact (((suppLE_oEnv W s r).mul (suppLE_wtOrdSignEnv s)).mul (suppLE_Jref W s r)).mul
                  (suppLE_Ds W s r (pauli L)))
          have hsum_r :
              ∑ r ∈ Rt,
                star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
                  ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                      (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                      ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                        envToRefEnv (W.Ds s r (pauli L))))) *
                    ((1 - (4 ^ k : ℂ)⁻¹) •
                      (liftData P (Ref k) (Lab2 k) (Lab2 k)
                        (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
                        blankProj P (Ref k) (Lab2 k) (Lab2 k) t)) *
                    liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *ᵥ
                    history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) =
              (1 - (4 ^ k : ℂ)⁻¹) *
                star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) ⬝ᵥ
                  ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                      W.compressRefEnvSet (slotsLT P.L t) (fun r =>
                        (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                          envToRefEnv (W.Ds s r (pauli L))))) *
                    liftData P (Ref k) (Lab2 k) (Lab2 k)
                      (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
                    history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t : ℕ)) := by
            rw [WeightData.compressRefEnvSet, Finset.mul_sum, LCTableVAux.liftRun_sum,
              Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hsamp_lt : SuppLT (t : ℕ) (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)) :=
              suppLT_sampEnvSet W (fun j hj => by
                simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj) r
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
              smul_eq_mul]
            congr 1
            have hmid_pull :
                liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                    (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                    ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                      envToRefEnv (W.Ds s r (pauli L))))) *
                  (liftData P (Ref k) (Lab2 k) (Lab2 k)
                    (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t) *
                  liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)) =
                liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                    ((envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                      ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                        envToRefEnv (W.Ds s r (pauli L)))) *
                      envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) *
                  liftData P (Ref k) (Lab2 k) (Lab2 k)
                    (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) *
                  blankProj P (Ref k) (Lab2 k) (Lab2 k) t := by
              set Z1 := refEnvZh' P k (Lab2 k) (Lab2 k) *
                (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                  envToRefEnv (W.Ds s r (pauli L))))
              set G := rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ
              set Smp := envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)
              calc liftRun P Z1 * (liftData P (Ref k) (Lab2 k) (Lab2 k) G *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t) * liftRun P Smp
                  = liftRun P Z1 * liftData P (Ref k) (Lab2 k) (Lab2 k) G *
                    (blankProj P (Ref k) (Lab2 k) (Lab2 k) t * liftRun P Smp) := by
                    simp only [Matrix.mul_assoc]
                _ = liftRun P Z1 * liftData P (Ref k) (Lab2 k) (Lab2 k) G *
                    (liftRun P Smp * blankProj P (Ref k) (Lab2 k) (Lab2 k) t) := by
                    rw [← liftRun_mul_blankProj P hsamp_lt le_rfl]
                _ = liftRun P Z1 * (liftData P (Ref k) (Lab2 k) (Lab2 k) G * liftRun P Smp) *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t := by simp only [Matrix.mul_assoc]
                _ = (liftRun P Z1 * liftRun P Smp) * liftData P (Ref k) (Lab2 k) (Lab2 k) G *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t := by
                    rw [liftData_mul_liftRun P G Smp]; simp only [Matrix.mul_assoc]
                _ = liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                      ((envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                        ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                          envToRefEnv (W.Ds s r (pauli L)))) * Smp)) *
                    liftData P (Ref k) (Lab2 k) (Lab2 k) G *
                    blankProj P (Ref k) (Lab2 k) (Lab2 k) t := by
                    have hmul : liftRun P Z1 * liftRun P Smp =
                        liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                          ((envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                            ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                              envToRefEnv (W.Ds s r (pauli L)))) * Smp)) := by
                      rw [← liftRun_mul]
                      refine congrArg (liftRun P) ?_
                      dsimp only [Z1]
                      simp only [Matrix.mul_assoc]
                    rw [hmul]
            have hsmul_l :
                (2 : ℂ) • (refEnvZh' P k (Lab2 k) (Lab2 k) *
                  (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                  (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                    envToRefEnv (W.Ds s r (pauli L)))) =
                refEnvZh' P k (Lab2 k) (Lab2 k) *
                  (envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                  ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                    envToRefEnv (W.Ds s r (pauli L)))) := by
              rw [Matrix.mul_smul]
            have hsmul_r :
                (2 : ℂ) • (refEnvZh' P k (Lab2 k) (Lab2 k) *
                  ((envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                    (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                      envToRefEnv (W.Ds s r (pauli L))) *
                    envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))) =
                refEnvZh' P k (Lab2 k) (Lab2 k) *
                  ((envToRefEnv (W.sampEnvSet (slotsLT P.L t) r))ᴴ *
                    ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
                      envToRefEnv (W.Ds s r (pauli L)))) *
                    envToRefEnv (W.sampEnvSet (slotsLT P.L t) r)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
            rw [hsmul_l, hsmul_r, hmid_pull, ← Matrix.mulVec_mulVec,
              blankProj_mulVec_history P _ _ _ le_rfl]
          rw [hsum_r, hcollapse_r]
  rw [Finset.sum_congr rfl hterm_t, ← Finset.mul_sum]
  rw [LCTableVAux.sum_slotsB_slotsA_eq P _, ← I_mul_Lstarθ_eq hp W θ]
  ring

/-- **Total `V`-variation circuit term** (C44 cases 1–3 combined, consumed by `LCTableG.table`):
`⟨v_first(θ) | Z_{h'} 𝒟_V v_first(θ)⟩ = i κ L_*(θ)`. -/
theorem tableV_circuit {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DV θ) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Lstarθ θ := by
  rw [← tableV_same hp W θ]
  unfold WeightData.DV
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [WeightData.BVsum, LCBackwardAAux.lift_sum, Matrix.sum_mulVec, Matrix.mulVec_sum,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dvV_eq_sum W H θ, Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_sum,
    Finset.sum_eq_single t]
  · rw [Matrix.mulVec_mulVec]
  · intro t' _ ht't
    rw [Matrix.mulVec_mulVec]
    rcases lt_or_gt_of_ne ht't with hlt | hgt
    · exact tableV_earlier hp W H hlt θ
    · exact tableV_later hp W H hgt θ
  · intro h
    exact absurd (Finset.mem_univ t) h

end Case3

end

end Indefinite.LC
