import Indefinite.LCTableV

/-!
# Regime-2 cancellation table, part A of `G`: `B^G` structure and `(V, G)` response setting (`LCTableGA`)

First, self-contained part of `LCTableG`, split off by the size rule of Tier C outline
Part 3.2.  Consumers
(`TCRegimeHigh`) import `Indefinite.LCTableG` only, which imports and re-exports this file.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`), the cancellation table and
eq. `(response)` in order `first` at `τ = 0`: "Since `G` does not occur in the final correction,
we can subtract its derivative without changing the output term in `(response)`."

**Plan.**  Tier C outline Part 5.3 (row `LCTableG`: imports `LCTableV`, LC C44 cases
4–8, `[H32]`, FL-22) and Part 3.2 (split rule); lower-bound outline D7, D9, D14, C44 (1.G and
2.D, cases 4–8), FL-21, FL-22 and §5.4 entry `LCTableG`; lower-bound appendix outline `[H32]`.

## Contents

* `W.BG` structural lemmas: `BG_eq_prefixSL`, `prefixSL_eq_compress_lt`, `suppLE_BG`,
  `ordFlipOddAt_BG`, `centeredTest_BG`, `BG_isHermitian`, `BGsum_isHermitian`, `BVsum_isHermitian`,
  `indepH'_BG`, `indepH'_BGsum`, `indepH'_BVsum`.
* `tableVGen` (`Π^C_0 Π_0 ⊗ H_F ⊗ 1_{Ref}`), `wtCorr S false` along `vFlow2`/`gFlow2`, and
  continuity of `wtCorr S false`, `dVB_v`, `dVA_g`, `dVB_g`.
* `VGIdx`, `vgFlow`, `tableResponseSetting W`, `tableResponseSetting_Mtest` (`= W.Mfirst`),
  `table_Mfirst_isHermitian`, `table_parityZ_comm_Mfirst`, `table_output_integral`.

## Main lemmas and proof routes

The following 6 results give the main steps.

1. `BG_eq_prefixSL`: unfold `WeightData.BG`, pull `-((1 - (4^k)⁻¹) * (4^k)⁻¹)` out of
   `W.compressRefEnv`, rewrite with `W.compressRefEnv_eq_set_univ`, and apply
   `W.compressRefEnvSet_eq_of_subset` to reduce `Finset.univ` to `slotsLE P.L s` (`W.c_past`,
   `W.Cu_past`, `W.Cv_past`; `commute_wtEnvReg_of_suppLT` + `suppLE_*`).
2. `prefixSL_eq_compress_lt`: reverse step 1 to rewrite `prefixSL W s L` as a full
   `W.compressRefEnv`, duplicate `W.oEnv s r` (`oEnv_mul_self`) and commute one copy right past
   `wtOrdSignEnv s`, `W.Jref s r`, `W.Ds s r (pauli L)` (`oEnv_eq_diag`, `wtOrdSignEnv_eq_diag`,
   `wtEnvReg_diagonal_commute`, `commute_ordKey_{Jref,op1_slotOut}`), apply `W.coin_average s`,
   absorb `wtOrdProjEnv s` into `wtOrdSignEnv s`, and reduce `univ.erase s` to `slotsLT P.L s`
   via `W.compressRefEnvSet_eq_of_subset`.
3. `tableCorr_mem_unitaryGroup`: block orthogonality of `wtCorrTarget S false θ` on paths `.zero`,
   `.bot` and `1 - Π_0 - Π_⊥` (`S.coreOp_mul_coreOp`, `S.conjTranspose_coreOp`,
   `conjTranspose_gate2_mul`, `S.pathProj_three_add_unusedProj`), lift through `wtAtCtrl 0`, tensor
   with `1_{Ref k}`.
4. `hasDerivAt_tableCorr_vFlow2`: show `wtCorr S false (vFlow2 H t θ) = wtCorr S false θ *
   (wtAtCtrl 0 (wtRot S .zero (fun h => pexp (pauli H) (flowSign h * t)) + (1 - S.pathProj .zero))
   ⊗ₖ 1)` via `vFlow2_apply` and `rightFlow_get`; differentiate entrywise via
   `hasDerivAt_pexp_apply_zero`.
5. `tableCorr_ideal_parity`: expand `idealOut` via `ideal_expect` (`LCErrorTests`) at `τ = 0`
   (`boxA2_tau_zero`, `krausOf_boxB2`).  Only `(ord f u v, ord g u' v)` and `(mark f u v, bot)`
   survive; `wtCorrᴴ` removes `V_{h+f+g}` and `W_{h+f}`, leaving branches fixed by `parityX S`.
6. `tableResponseSetting_Mtest`: expand via `Fintype.sum_sum_type` (`Sum.inr` vanishes), convert
   `Sum.inl` to `Finset.univ.erase 0`, apply `outRefOp_tableVGen_eq_ctrlPathProj_mul_op1`,
   `W.compressOut_lift`, `wtOutRegs_op1_out_comm_lift`, `W.Jout_expand t r`, and swap `(t, s)` to
   `(s, t)` to match `W.Mfirst`.

Private helpers go in the namespace `Indefinite.LC.LCTableGAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Structural properties of `W.BG`, `W.BGsum`, `W.BVsum` -/

section BGProps

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

private theorem prefixSL_eq_compressRefEnv {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (L : PIdx k) :
    prefixSL W s L = W.compressRefEnv fun r =>
      (2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
        envToRefEnv (W.Ds s r (pauli L))) := by
  rw [prefixSL, W.compressRefEnv_eq_set_univ]
  symm
  refine W.compressRefEnvSet_eq_of_subset (Finset.subset_univ (slotsLE P.L s)) _ ?_ ?_
  · intro r r' hr _
    have hlt : ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) → r j = r' j := fun j hj =>
      hr j (by simp only [slotsLE, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj.le)
    have hrs : r s = r' s := hr s (by simp [slotsLE])
    have ho : W.oEnv s r = W.oEnv s r' := by simp [WeightData.oEnv, hrs]
    have hc : W.c s r = W.c s r' := W.c_past s r r' hlt
    have hCu : W.Cu s r = W.Cu s r' := W.Cu_past s r r' hlt
    have hCv : W.Cv s r = W.Cv s r' := W.Cv_past s r r' hlt
    have hJ : W.Jref s r = W.Jref s r' := by simp [WeightData.Jref, hc, hCu]
    have hD : W.Ds s r (pauli L) = W.Ds s r' (pauli L) := by simp [WeightData.Ds, WeightData.Rs, hCv]
    rw [ho, hJ, hD]
  · intro r j _ hjnot M
    have hsupp : SuppLE (s : ℕ) ((2 : ℂ) • (envToRefEnv (W.oEnv s r * wtOrdSignEnv s) *
        W.Jref s r * envToRefEnv (W.Ds s r (pauli L)))) := by
      refine SuppLT.smul ?_ _
      rw [envToRefEnv_mul]
      exact (((suppLE_oEnv W s r).mul (suppLE_wtOrdSignEnv s)).mul (suppLE_Jref W s r)).mul
        (suppLE_Ds W s r (pauli L))
    have hle : (s : ℕ) + 1 ≤ (j : ℕ) := by
      simp only [slotsLE, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
      exact hjnot
    exact commute_wtEnvReg_of_suppLT hsupp hle M

private theorem commute_ordKey_prefixInner {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (L : PIdx k) (r : Fin P.L → W.Sm) (g : Option (Fin 2) → ℂ) :
    Commute (envToRefEnv (L := P.L) (k := k) (wtEnvReg s (Matrix.diagonal (g ∘ ordSignKey))))
      (envToRefEnv (wtOrdSignEnv (L := P.L) (k := k) s) * W.Jref s r *
        envToRefEnv (W.Ds s r (pauli L))) := by
  have c1 : Commute (envToRefEnv (L := P.L) (k := k) (wtEnvReg s (Matrix.diagonal (g ∘ ordSignKey))))
      (envToRefEnv (wtOrdSignEnv (L := P.L) (k := k) s)) := by
    refine commute_envToRefEnv ?_
    rw [wtOrdSignEnv_eq_diag s]
    exact wtEnvReg_diagonal_commute s s _ _
  have c2 : Commute (envToRefEnv (L := P.L) (k := k) (wtEnvReg s (Matrix.diagonal (g ∘ ordSignKey))))
      (W.Jref s r) :=
    commute_ordKey_Jref W s s r g
  have c3 : Commute (envToRefEnv (L := P.L) (k := k) (wtEnvReg s (Matrix.diagonal (g ∘ ordSignKey))))
      (envToRefEnv (W.Ds s r (pauli L))) :=
    commute_envToRefEnv (commute_ordKey_op1_slotOut s s _ g)
  exact (c1.mul_right c2).mul_right c3

private theorem compressRefEnv_smul {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (z : ℂ) (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressRefEnv (fun r => z • X r) = z • W.compressRefEnv X := by
  simp only [WeightData.compressRefEnv, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem compressOut_lift {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (X : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k)) :
    W.compressOut (fun r => lift P (X r)) = lift P (W.compressRefEnv X) := by
  rw [W.compressRefEnv_eq_set_univ]
  have h := W.compressOutSet_lift Finset.univ X
  simpa only [WeightData.compressOut, WeightData.compressOutSet, WeightData.sampOut,
    WeightData.sampOutSet, WeightData.sampRefEnv, WeightData.sampEnv, Finset.mem_univ,
    not_true_eq_false, IsEmpty.forall_iff, implies_true, Finset.filter_true] using h

/-- **Reduction of `W.BG L s` to `prefixSL W s L`**: at an `A`-slot `s`, cancelling later sample
measurements (`j > s`) gives `W.BG L s = -(κ / N) • prefixSL W s L`. -/
theorem BG_eq_prefixSL (W : WeightData S p P) (L : PIdx k) {s : Fin P.L}
    (hs : P.pattern s = false) :
    W.BG L s = (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • prefixSL W s L := by
  simp only [WeightData.BG, if_pos hs]
  rw [compressRefEnv_smul, prefixSL_eq_compressRefEnv]

/-- **Coin-averaged, slot-reduced form of `prefixSL W s L`** (FL-21): averaging the sampling coin
at slot `s` (`W.coin_average s`) and cancelling slots `> s` reduces `prefixSL W s L` to a
compression over `slotsLT P.L s`. -/
theorem prefixSL_eq_compress_lt (W : WeightData S p P) (s : Fin P.L) (L : PIdx k) :
    prefixSL W s L = W.compressRefEnvSet (slotsLT P.L s) fun r =>
      envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L)) := by
  let Z : (Fin P.L → W.Sm) → CMatrix (RefEnv2 P.L k) := fun r =>
    envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))
  have h1 : prefixSL W s L = W.compressRefEnv fun r =>
      (2 : ℂ) • (envToRefEnv (W.oEnv s r) * Z r * envToRefEnv (W.oEnv s r)) := by
    rw [prefixSL_eq_compressRefEnv]
    congr 1; funext r; congr 1
    have hcomm : Commute (envToRefEnv (W.oEnv s r)) (Z r) := by
      rw [oEnv_eq_diag W s r]
      exact commute_ordKey_prefixInner W s L r _
    calc envToRefEnv (W.oEnv s r * wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))
        = envToRefEnv (W.oEnv s r * W.oEnv s r * wtOrdSignEnv s) * W.Jref s r *
            envToRefEnv (W.Ds s r (pauli L)) := by rw [oEnv_mul_self]
      _ = envToRefEnv (W.oEnv s r) * (envToRefEnv (W.oEnv s r) * Z r) := by
            simp only [Z, envToRefEnv_mul, Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv s r) * Z r * envToRefEnv (W.oEnv s r) := by
            rw [Matrix.mul_assoc, hcomm.eq]
  rw [h1, W.coin_average s Z]
  have habsorb : ∀ r, envToRefEnv (wtOrdProjEnv s) * Z r * envToRefEnv (wtOrdProjEnv s) = Z r := by
    intro r
    have hcomm : Commute (envToRefEnv (wtOrdProjEnv s)) (Z r) := by
      rw [wtOrdProjEnv_eq_diag s]
      exact commute_ordKey_prefixInner W s L r _
    calc envToRefEnv (wtOrdProjEnv s) * Z r * envToRefEnv (wtOrdProjEnv s)
        = envToRefEnv (wtOrdProjEnv s) * (envToRefEnv (wtOrdProjEnv s) * Z r) := by
            rw [Matrix.mul_assoc, ← hcomm.eq]
      _ = (envToRefEnv (wtOrdProjEnv s) * envToRefEnv (wtOrdProjEnv s)) * Z r := by
            simp only [Matrix.mul_assoc]
      _ = envToRefEnv (wtOrdProjEnv s) * Z r := by
            rw [← envToRefEnv_mul, wtOrdProjEnv, ← wtEnvReg_mul, wtOrdProjReg_mul_self]
      _ = Z r := by
            simp only [Z, ← Matrix.mul_assoc, ← envToRefEnv_mul, wtOrdProjEnv_mul_wtOrdSignEnv]
  simp_rw [habsorb]
  refine W.compressRefEnvSet_eq_of_subset ?_ Z ?_ ?_
  · intro j hj
    simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hj, Finset.mem_univ j⟩
  · intro r r' hr _
    have hlt : ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) → r j = r' j := fun j hj =>
      hr j (by simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
    have hc : W.c s r = W.c s r' := W.c_past s r r' hlt
    have hCu : W.Cu s r = W.Cu s r' := W.Cu_past s r r' hlt
    have hCv : W.Cv s r = W.Cv s r' := W.Cv_past s r r' hlt
    simp only [Z, WeightData.Jref, WeightData.Ds, WeightData.Rs, hc, hCu, hCv]
  · intro r j hjE hjnot M
    have hne : j ≠ s := (Finset.mem_erase.mp hjE).1
    have hge : (s : ℕ) ≤ (j : ℕ) := by
      simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
      exact hjnot
    have hle : (s : ℕ) + 1 ≤ (j : ℕ) :=
      lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
    have hsupp : SuppLE (s : ℕ) (Z r) :=
      ((suppLE_wtOrdSignEnv s).mul (suppLE_Jref W s r)).mul (suppLE_Ds W s r (pauli L))
    exact commute_wtEnvReg_of_suppLT hsupp hle M

/-- `W.BG L s` is supported up to slot `s`. -/
theorem suppLE_BG (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    SuppLE (s : ℕ) (W.BG L s) := by
  by_cases hs : P.pattern s = false
  · rw [BG_eq_prefixSL W L hs]; exact (suppLE_prefixSL W s L).smul _
  · rw [WeightData.BG, if_neg hs]; exact suppLT_zero _

/-- `W.BG L s` is ordinary-flip-odd at slot `s` (for every `L : PIdx k`, including `L = 0`). -/
theorem ordFlipOddAt_BG (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    OrdFlipOddAt s (W.BG L s) := by
  by_cases hs : P.pattern s = false
  · rw [BG_eq_prefixSL W L hs, prefixSL_eq_compress_lt W s L]
    refine OrdFlipOddAt.smul (OrdFlipOddAt.sum _ fun r _ => ?_) _
    have hsamp : OrdFlipEvenAt s (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) :=
      ordFlipEvenAt_of_suppLT (suppLT_sampEnvSet W (fun j hj => by
        simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj) r)
    exact (hsamp.conjTranspose.mul_odd
      (((ordFlipOddAt_wtOrdSignEnv s).mul_even (ordFlipEvenAt_Jref W s s r)).mul_even
        (ordFlipEvenAt_op1_slotOut s s _))).mul_even hsamp
  · simp [WeightData.BG, hs, ordFlipOddAt_zero]

/-- **Cases 5–6 centering**: `W.BG L s` is a centered test at slot `s` for every `L : PIdx k`
(never uses `Tr L = 0`, FL-22). -/
theorem centeredTest_BG (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) (θ : Theta2 k) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) s (W.BG L s) :=
  centeredTest_of_ordFlipOddAt (ordFlipOddAt_BG W L s) θ

/-- `W.BG L s` is Hermitian. -/
theorem BG_isHermitian (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) :
    (W.BG L s).IsHermitian := by
  by_cases hs : P.pattern s = false
  · simp only [WeightData.BG, if_pos hs]
    refine compressRefEnv_isHermitian W fun r => ?_
    show (((-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) • _))ᴴ) = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      show star (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) =
        -((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹) by simp,
      show star (2 : ℂ) = (2 : ℂ) by simp]
    congr 2
    have hA : (envToRefEnv (W.oEnv s r * wtOrdSignEnv s)).IsHermitian := by
      refine envToRefEnv_isHermitian ?_
      have hos := W.oEnv_isHermitian s r; have hss := wtOrdSignEnv_isHermitian (L := P.L) (k := k) s
      rw [oEnv_eq_diag W s r] at hos ⊢; rw [wtOrdSignEnv_eq_diag s] at hss ⊢
      exact isHermitian_mul_of_commute hos hss (wtEnvReg_diagonal_commute _ _ _ _)
    have hC : (envToRefEnv (W.Ds s r (pauli L))).IsHermitian :=
      envToRefEnv_isHermitian (W.Ds_isHermitian s r (pauli_isHermitian L))
    have cAB : Commute (envToRefEnv (W.oEnv s r * wtOrdSignEnv s)) (W.Jref s r) := by
      simp only [envToRefEnv_mul, oEnv_eq_diag W, wtOrdSignEnv_eq_diag]
      exact (commute_ordKey_Jref W s s r _).mul_left (commute_ordKey_Jref W s s r _)
    have cAC : Commute (envToRefEnv (W.oEnv s r * wtOrdSignEnv s))
        (envToRefEnv (W.Ds s r (pauli L))) := by
      refine commute_envToRefEnv ?_
      simp only [oEnv_eq_diag W, wtOrdSignEnv_eq_diag, WeightData.Ds]
      exact (commute_ordKey_op1_slotOut s s _ _).mul_left (commute_ordKey_op1_slotOut s s _ _)
    have cBC : Commute (W.Jref s r) (envToRefEnv (W.Ds s r (pauli L))) := by
      rw [W.Jref_expand s r, WeightData.Ds]
      exact Commute.smul_left (Commute.sum_left _ _ _ fun H _ =>
        (wtRefEnvRegs_op1_ref_comm_envToRefEnv _ _).mul_left
          (commute_envToRefEnv ((W.Ui_uSupp s r _).commute_op1_slotOut s _))) _
    exact (isHermitian_mul_of_commute
      (isHermitian_mul_of_commute hA (W.Jref_isHermitian s r) cAB) hC (cAC.mul_left cBC)).eq
  · simp [WeightData.BG, hs, Matrix.isHermitian_zero]

theorem BGsum_isHermitian (W : WeightData S p P) (L : PIdx k) : (W.BGsum L).IsHermitian := by
  show (∑ s : Fin P.L, W.BG L s)ᴴ = ∑ s : Fin P.L, W.BG L s
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => (BG_isHermitian W L s).eq

theorem BVsum_isHermitian (W : WeightData S p P) (H : PIdx k) : (W.BVsum H).IsHermitian := by
  show (∑ t : Fin P.L, W.BV H t)ᴴ = ∑ t : Fin P.L, W.BV H t
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ => (BV_isHermitian W H t).eq

theorem indepH'_BG (W : WeightData S p P) (L : PIdx k) (s : Fin P.L) : IndepH' (W.BG L s) := by
  by_cases hs : P.pattern s = false
  · simp only [WeightData.BG, if_pos hs]
    refine indepH'_compressRefEnv W fun r =>
      ((((indepH'_envToRefEnv _).mul (indepH'_Jref W s r)).mul
        (indepH'_envToRefEnv _)).smul _).smul _
  · simp [WeightData.BG, hs, indepH'_zero]

theorem indepH'_BGsum (W : WeightData S p P) (L : PIdx k) : IndepH' (W.BGsum L) :=
  IndepH'.sum _ fun s _ => indepH'_BG W L s

theorem indepH'_BVsum (W : WeightData S p P) (H : PIdx k) : IndepH' (W.BVsum H) :=
  IndepH'.sum _ fun t _ => indepH'_BV W H t

end BGProps

/-! ### The `V`-variation correction generator `tableVGen` -/

section TableVGen

variable {k D : ℕ}

/-- **The `V`-variation correction generator** `K_H = Π^C_0 Π_0 ⊗ H_F ⊗ 1_{Ref}` (LC D9, C44):
satisfies `∂_{V, H} C_first = C_first (i Z_h K_H)` along `vFlow2 H`. -/
def tableVGen (S : TC.Sectors k D) (H : PIdx k) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
    S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H)) ⊗ₖ (1 : CMatrix (Ref k))

theorem tableVGen_outOnly (S : TC.Sectors k D) (H : PIdx k) :
    ∃ T : CMatrix (Fin 2 × Fin D), tableVGen S H = T ⊗ₖ (1 : CMatrix (Ref k)) :=
  ⟨_, rfl⟩

theorem tableVGen_isHermitian (S : TC.Sectors k D) (H : PIdx k) :
    (tableVGen S H).IsHermitian := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := fun c => by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  show (tableVGen S H)ᴴ = tableVGen S H
  simp only [tableVGen, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    S.conjTranspose_coreOp, (pauli_isHermitian H).eq, hsingle]

theorem tableVGen_comm_outZh (S : TC.Sectors k D) (H : PIdx k) :
    tableVGen S H * outZh S = outZh S * tableVGen S H := by
  simp only [tableVGen, outZh, TC.Sectors.Zh, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, S.coreOp_mul_qubitOp, S.qubitOp_mul_coreOp]

/-- Lifting `tableVGen S H` to `OmegaOut2 P k` factors as `Π^C_0 Π_0` times the output register
operator `(wtOutRegs P S).op1 .out (pauli H)`. -/
theorem outRefOp_tableVGen_eq_ctrlPathProj_mul_op1
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D) (H : PIdx k) :
    outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H) =
      outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) *
        (wtOutRegs P S).op1 .out (pauli H) := by
  have hdata : S.pathProj .zero * S.lens.op (pauli H) =
      S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H) := by
    have h : S.pathProj .zero * S.dataOp (pauli H) =
        S.pathProj .zero * (S.lens.op (pauli H) + S.unusedProj) :=
      congrArg (S.pathProj .zero * ·) (S.dataOp_eq_lens_op (pauli H))
    rw [Matrix.mul_add, S.pathProj_mul_unusedProj, add_zero] at h
    rw [← h, TC.Sectors.pathProj, S.coreOp_mul_dataOp, Matrix.one_mul]
  have hop1 : (wtOutRegs P S).op1 .out (pauli H) =
      outRefOp P (Lab2 k) (Lab2 k)
        (((1 : CMatrix (Fin 2)) ⊗ₖ S.lens.op (pauli H)) ⊗ₖ (1 : CMatrix (Ref k))) := by
    ext ⟨⟨⟨c, x⟩, j⟩, r, κ⟩ ⟨⟨⟨c', x'⟩, j'⟩, r', κ'⟩
    rw [wtOutRegs, TC.Regs.cfg_op1_out, wtOutDataLens, TC.Lens.op_fst, TC.Lens.op_snd,
      outRefOp_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : j = j' ∧ κ = κ'
    · rcases h with ⟨rfl, rfl⟩; by_cases hr : r = r' <;> simp [hr]
    · rw [if_neg h]; have : ¬(r = r' ∧ κ = κ') ∨ j ≠ j' := by tauto
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  rw [hop1, outRefOp_mul, wtCtrlPathProj, tableVGen]
  congr 1; simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hdata]

end TableVGen

/-! ### Order-`first` correction `wtCorr S false` and continuity of `(V, G)` derivatives -/

namespace LCTableGAAux

theorem continuous_coreOp_data {k D : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {f : Θ → CMatrix (TC.Dat k)} (hf : Continuous f) :
    Continuous fun θ => S.coreOp P Q (f θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
  · simp only [TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_lvl, Matrix.kroneckerMap_apply]
    exact continuous_const.mul
      (continuous_const.mul ((continuous_apply u').comp ((continuous_apply u).comp hf)))
  · simp only [TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_unusedLvl]; exact continuous_const
  · simp only [TC.Sectors.coreOp, TC.Sectors.blockOp_apply_unusedLvl_lvl]; exact continuous_const
  · simp only [TC.Sectors.coreOp, TC.Sectors.blockOp_apply_unusedLvl_unusedLvl, Matrix.zero_apply]
    exact continuous_const

theorem continuous_kron_const {α β γ δ : Type*} {Θ : Type*} [TopologicalSpace Θ]
    {f : Θ → Matrix α β ℂ} (hf : Continuous f) (C : Matrix γ δ ℂ) :
    Continuous fun θ => f θ ⊗ₖ C :=
  continuous_matrix fun i j =>
    ((continuous_apply j.1).comp ((continuous_apply i.1).comp hf)).mul continuous_const

theorem continuous_const_kron {α β γ δ : Type*} {Θ : Type*} [TopologicalSpace Θ]
    (C : Matrix α β ℂ) {f : Θ → Matrix γ δ ℂ} (hf : Continuous f) :
    Continuous fun θ => C ⊗ₖ f θ :=
  continuous_matrix fun i j =>
    continuous_const.mul ((continuous_apply j.2).comp ((continuous_apply i.2).comp hf))

theorem continuous_gate2_proj {k : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {proj : Θ → Pair (Bits k)} (hp : Continuous proj) (h : Fin 2) :
    Continuous fun θ => gate2 (proj θ) h :=
  continuous_subtype_val.comp ((continuous_pair_get h).comp hp)

theorem continuous_rotGen {k D : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (S : TC.Sectors k D) (x : TC.Path) {R : Fin 2 → Θ → CMatrix (TC.Dat k)}
    (hR : ∀ h, Continuous (R h)) (K : CMatrix (TC.Dat k)) :
    Continuous fun θ => rotGen S x (fun h => R h θ) K := by
  unfold rotGen
  refine continuous_finsetSum _ fun h _ => continuous_const.smul ?_
  exact continuous_coreOp_data S _ _ (((hR h).matrix_mul continuous_const).matrix_mul
    (hR h).matrix_conjTranspose)

private theorem wtRot_conjTranspose {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) :
    (wtRot S x R)ᴴ = wtRot S x (fun h => (R h)ᴴ) := by
  simp only [wtRot, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one]

private theorem coreOp_sum_mid {k D : ℕ} {ι : Type*} (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (t : Finset ι) (Q : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (A : CMatrix (TC.Dat k)) :
    S.coreOp P (∑ i ∈ t, Q i) A = ∑ i ∈ t, S.coreOp P (Q i) A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [TC.Sectors.coreOp_zero_mid]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TC.Sectors.coreOp_add_mid, ih]

private theorem wtRot_mul_wtRot {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path)
    (R R' : Fin 2 → CMatrix (TC.Dat k)) :
    wtRot S x R * wtRot S y R' =
      if x = y then wtRot S x (fun h => R h * R' h) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, wtRot, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h]
    · simp only [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
    · intro h' _ hh'
      rw [TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne (1 : ℂ) h' h' h hh', TC.Sectors.coreOp_zero_mid]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  · simp only [if_neg hxy, wtRot, Finset.sum_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne (1 : ℂ) x x y hxy,
      TC.Sectors.coreOp_zero_left]

private theorem wtRot_one {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path) :
    wtRot S x (fun _ => 1) = S.pathProj x := by
  rw [wtRot, TC.Sectors.pathProj, ← coreOp_sum_mid]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

private theorem wtRot_mul_pathProj_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) :
    wtRot S x R * S.pathProj y = 0 := by
  rw [← wtRot_one S y, wtRot_mul_wtRot, if_neg hxy]

private theorem pathProj_mul_wtRot_of_ne {k D : ℕ} (S : TC.Sectors k D) {x y : TC.Path}
    (hxy : x ≠ y) (R : Fin 2 → CMatrix (TC.Dat k)) :
    S.pathProj x * wtRot S y R = 0 := by
  rw [← wtRot_one S x, wtRot_mul_wtRot, if_neg hxy]

private theorem wtRot_mul_unusedProj {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : wtRot S x R * S.unusedProj = 0 := by
  simp only [wtRot, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj, Finset.sum_const_zero]

private theorem unusedProj_mul_wtRot {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (R : Fin 2 → CMatrix (TC.Dat k)) : S.unusedProj * wtRot S x R = 0 := by
  simp only [wtRot, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp, Finset.sum_const_zero]

private theorem wtCorrTarget_false_eq {k D : ℕ} (S : TC.Sectors k D) (θ : Theta2 k) :
    wtCorrTarget S false θ =
      wtRot S .zero (gate2 θ.V) + wtRot S .bot (gate2 θ.W) +
        (S.pathProj .one + S.unusedProj) := by
  have h1 := S.pathProj_three_add_unusedProj
  have hq : 1 - S.pathProj .zero - S.pathProj .bot = S.pathProj .one + S.unusedProj := by
    rw [← h1]; abel
  rw [wtCorrTarget, hq]

private theorem pexp_flowSign_mul {k : ℕ} (H : PIdx k) (h : Fin 2) (t : ℝ) :
    pexp (pauli H) (flowSign h * t) =
      (Real.cos t : ℂ) • (1 : CMatrix (TC.Dat k)) +
        ((Real.sin t : ℂ) * (Complex.I * (flowSign h : ℂ))) • pauli H := by
  fin_cases h
  · simp [pexp, flowSign]; ring_nf
  · simp [pexp, flowSign, Real.cos_neg, Real.sin_neg]; congr 1; ring_nf

private theorem Zh_mul_coreOp_one {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path)
    (K : CMatrix (TC.Dat k)) :
    S.Zh * S.coreOp (Matrix.single x x 1) 1 K =
      ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) K := by
  rw [TC.Sectors.Zh, TC.Sectors.qubitOp_mul_coreOp, Matrix.mul_one]
  have hz : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ h : Fin 2, (flowSign h : ℂ) • Matrix.single h h (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, flowSign]
  rw [hz, coreOp_sum_mid]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TC.Sectors.coreOp_smul_mid]

private theorem parityX_mulVec_bell {k D : ℕ} (S : TC.Sectors k D) (x : TC.Path) (δ : Fin 2)
    (v u : TC.Dat k) (z : ℂ) :
    parityX S *ᵥ
        (fun y : (Fin 2 × Fin D) × Ref k =>
          if y.1.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 = u ∧ y.1.2 = S.lvl x (y.2.2.2 + δ) v then z
          else 0) =
      fun y : (Fin 2 × Fin D) × Ref k =>
        if y.1.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 = u ∧ y.1.2 = S.lvl x (y.2.2.2 + δ) v then z
        else 0 := by
  have hXh : ∀ i : Fin D, ∀ h : Fin 2, ∀ w : TC.Dat k,
      S.Xh i (S.lvl x h w) = if i = S.lvl x (h + 1) w then 1 else 0 := by
    intro i h w
    rcases S.lvl_or_unusedLvl i with ⟨x', h', w', rfl⟩ | ⟨a, rfl⟩
    · simp only [TC.Sectors.Xh, TC.Sectors.qubitOp, TC.Sectors.blockOp_apply_lvl_lvl,
        Matrix.kroneckerMap_apply, Matrix.one_apply, S.lvl_inj]
      fin_cases h <;> fin_cases h' <;> by_cases hx : x = x' <;> by_cases hw : w = w' <;>
        simp [hx, hw, eq_comm]
    · simp only [TC.Sectors.Xh, TC.Sectors.qubitOp, TC.Sectors.blockOp_apply_unusedLvl_lvl,
        S.unusedLvl_ne_lvl]
      simp
  funext ⟨⟨C, i⟩, ⟨c, ⟨r, h'⟩⟩⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type, parityX, refQubitOp, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have hsum_eval :
      (∑ x₁ : Fin D, ∑ x₂ : Fin 2, ∑ x₃ : TC.Dat k, ∑ x₄ : Fin 2,
        S.Xh i x₁ * ((if c = x₂ then 1 else 0) * ((if r = x₃ then 1 else 0) * !![0, 1; 1, 0] h' x₄)) *
          if C = 0 ∧ x₂ = 0 ∧ x₃ = u ∧ x₁ = S.lvl x (x₄ + δ) v then z else 0) =
      if C = 0 ∧ c = 0 ∧ r = u ∧ i = S.lvl x (h' + δ) v then z else 0 := by
    have hinner : ∀ x₁ : Fin D,
        (∑ x₂ : Fin 2, ∑ x₃ : TC.Dat k, ∑ x₄ : Fin 2,
          S.Xh i x₁ * ((if c = x₂ then 1 else 0) * ((if r = x₃ then 1 else 0) * !![0, 1; 1, 0] h' x₄)) *
            if C = 0 ∧ x₂ = 0 ∧ x₃ = u ∧ x₁ = S.lvl x (x₄ + δ) v then z else 0) =
        S.Xh i x₁ * (if C = 0 ∧ c = 0 ∧ r = u ∧ x₁ = S.lvl x (h' + 1 + δ) v then z else 0) := by
      intro x₁
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single (h' + 1)]
          · have hp : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' (h' + 1) = 1 := by
              fin_cases h' <;> simp
            simp [hp]
          · intro x₄ _ hx₄
            have hp : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) h' x₄ = 0 := by
              fin_cases h' <;> fin_cases x₄ <;> simp_all
            simp [hp]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x₃ _ hx₃; exact Finset.sum_eq_zero fun x₄ _ => by simp [Ne.symm hx₃]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₂ _ hx₂
        exact Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => by simp [Ne.symm hx₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    by_cases hcond : C = 0 ∧ c = 0 ∧ r = u
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [true_and]
      rw [Finset.sum_eq_single (S.lvl x (h' + 1 + δ) v)]
      · have hh : h' + 1 + δ + 1 = h' + δ := by fin_cases h' <;> fin_cases δ <;> decide
        rw [if_pos rfl, hXh, hh]
        split_ifs <;> simp
      · intro x₁ _ hx₁; simp [hx₁]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hfalse : ¬(C = 0 ∧ c = 0 ∧ r = u ∧ i = S.lvl x (h' + δ) v) :=
        fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
      rw [if_neg hfalse]
      refine Finset.sum_eq_zero fun x₁ _ => ?_
      have hf : ¬(C = 0 ∧ c = 0 ∧ r = u ∧ x₁ = S.lvl x (h' + 1 + δ) v) :=
        fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hf]
  rw [Finset.sum_eq_single C]
  · simp only [↓reduceIte, one_mul]
    exact hsum_eval
  · intro C' _ hC'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hC']
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem coreOp_mulVec_lvl {k D : ℕ} (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : CMatrix (TC.Dat k))
    (x y : TC.Path) (h h' : Fin 2) (u v : TC.Dat k) :
    S.coreOp P Q A (S.lvl y h' v) (S.lvl x h u) = P y x * Q h' h * A v u := by
  simp only [TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_lvl, Matrix.kroneckerMap_apply]
  ring

private theorem flipWire_apply_lvl {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) (i : Fin D) (h : Fin 2) (r : TC.Dat k) :
    flipWire S x y f R G a b i (S.lvl x h r) =
      if ∃ w, i = S.lvl y (h + f) w then
        ∑ w, (if i = S.lvl y (h + f) w then (R (h + f)) w a * (G h) b r else 0)
      else 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨y', h', w', rfl⟩ | ⟨c, rfl⟩
  · simp only [flipWire, Matrix.sum_apply, coreOp_mulVec_lvl, Matrix.single_apply,
      Matrix.mul_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single h]
    · by_cases hy : y' = y
      · subst hy
        by_cases hh : h' = h + f
        · subst hh
          simp only [true_and, and_self, ↓reduceIte, one_mul, S.lvl_inj]
          rw [if_pos ⟨w', rfl⟩]
          have hL : ∑ x₂ : TC.Dat k,
              (∑ x₁ : TC.Dat k, if a = x₁ ∧ b = x₂ then R (h + f) w' x₁ else 0) * G h x₂ r =
              R (h + f) w' a * G h b r := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro x₁ _ hx₁; simp [Ne.symm hx₁]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x₂ _ hx₂
              have hz : ∑ x₁ : TC.Dat k, (if a = x₁ ∧ b = x₂ then R (h + f) w' x₁ else 0) = 0 :=
                Finset.sum_eq_zero fun x₁ _ => by simp [Ne.symm hx₂]
              rw [hz, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hR : ∑ w : TC.Dat k, (if w' = w then R (h + f) w a * G h b r else 0) =
              R (h + f) w' a * G h b r := by
            rw [Finset.sum_eq_single w']
            · simp
            · intro w _ hw; rw [if_neg (Ne.symm hw)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          exact hL.trans hR.symm
        · simp [hh, Ne.symm hh, S.lvl_inj]
      · simp [hy, Ne.symm hy, S.lvl_inj]
    · intro h₁ _ hh₁; simp [hh₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [flipWire, TC.Sectors.coreOp, TC.Sectors.blockOp_apply_unusedLvl_lvl, S.unusedLvl_ne_lvl]

private theorem flipWire_apply_lvl_ne {k D : ℕ} (S : TC.Sectors k D) {x x₀ : TC.Path}
    (hx : x ≠ x₀) (y : TC.Path) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k)
    (i : Fin D) (h : Fin 2) (r : TC.Dat k) :
    flipWire S x y f R G a b i (S.lvl x₀ h r) = 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨y', h', w', rfl⟩ | ⟨c, rfl⟩
  · simp only [flipWire, Matrix.sum_apply, coreOp_mulVec_lvl, Matrix.single_apply, hx,
      and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · simp [flipWire, TC.Sectors.coreOp, TC.Sectors.blockOp_apply_unusedLvl_lvl]

private theorem hfw_mul_left_aux {k D : ℕ} (S : TC.Sectors k D)
    (x y : TC.Path) (f : Fin 2) (R' R G : Fin 2 → CMatrix (TC.Dat k)) (c d : TC.Dat k) :
    wtRot S y R' * flipWire S x y f R G c d =
      flipWire S x y f (fun h => R' h * R h) G c d := by
  simp only [wtRot, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · simp only [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
      Matrix.mul_assoc]
  · intro h₁ _ hh₁
    rw [TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne (1 : ℂ) h₁ h₁ (h + f) hh₁, TC.Sectors.coreOp_zero_mid]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem wtRot_mul_flipWire_of_ne {k D : ℕ} (S : TC.Sectors k D)
    {y' y : TC.Path} (hne : y' ≠ y) (x : TC.Path) (f : Fin 2)
    (R' R G : Fin 2 → CMatrix (TC.Dat k)) (c d : TC.Dat k) :
    wtRot S y' R' * flipWire S x y f R G c d = 0 := by
  simp only [wtRot, flipWire, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h₁ _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne (1 : ℂ) y' y' y hne,
    TC.Sectors.coreOp_zero_left]

private theorem flipWire_mul_flipWire_of_ne {k D : ℕ} (S : TC.Sectors k D)
    {y x' : TC.Path} (hne : y ≠ x') (x y' : TC.Path) (f f' : Fin 2)
    (R G R' G' : Fin 2 → CMatrix (TC.Dat k)) (c d c' d' : TC.Dat k) :
    flipWire S x' y' f' R' G' c' d' * flipWire S x y f R G c d = 0 := by
  simp only [flipWire, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne (1 : ℂ) y' x' y hne.symm,
    TC.Sectors.coreOp_zero_left]

private theorem wtCorrTarget_adj_mul_branchB2_branchA2 {k D : ℕ} (S : TC.Sectors k D)
    (p : ℝ) (θ : Theta2 k) (a b : Lab2 k) (u : TC.Dat k) :
    ∃ (x : TC.Path) (δ : Fin 2) (v : TC.Dat k) (z : ℂ),
      ∀ (i : Fin D) (h' : Fin 2),
        ((wtCorrTarget S false θ)ᴴ * branchB2 S θ b * branchA2 S p θ a) i (S.lvl .zero h' u) =
          if i = S.lvl x (h' + δ) v then z else 0 := by
  have hwt_adj : (wtCorrTarget S false θ)ᴴ =
      wtRot S .zero (fun h => (gate2 θ.V h)ᴴ) + wtRot S .bot (fun h => (gate2 θ.W h)ᴴ) +
        (S.pathProj .one + S.unusedProj) := by
    rw [wtCorrTarget_false_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, wtRot_conjTranspose, wtRot_conjTranspose,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj]
  have hfw_one_apply : ∀ (y : TC.Path) (f : Fin 2) (c d : TC.Dat k) (i : Fin D) (h' : Fin 2),
      flipWire S .zero y f (fun _ => 1) 1 c d i (S.lvl .zero h' u) =
        if i = S.lvl y (h' + f) c then (if u = d then 1 else 0) else 0 := by
    intro y f c d i h'
    rw [flipWire_apply_lvl]
    by_cases hu : u = d
    · subst hu
      simp only [Pi.one_apply, Matrix.one_apply]
      by_cases hi : i = S.lvl y (h' + f) c
      · subst hi
        rw [if_pos ⟨c, rfl⟩, if_pos rfl, Finset.sum_eq_single c]
        · simp
        · intro w _ hw; rw [if_neg (fun heq => hw (S.lvl_inj.mp heq).2.2.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hi]
        split_ifs with hex
        · refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hw : w = c
          · subst hw; rw [if_neg hi]
          · simp [hw]
        · rfl
    · have h0 : (1 : Fin 2 → CMatrix (TC.Dat k)) h' d u = 0 := Matrix.one_apply_ne (Ne.symm hu)
      simp only [hu, ↓reduceIte, ite_self, h0, mul_zero, Finset.sum_const_zero]
  cases a with
  | ord f u₀ v₀ =>
    cases b with
    | ord g u₁ v₁ =>
      refine ⟨.zero, f + g, u₁,
        if v₁ = v₀ ∧ u = u₀ then amp2 k * (amp2 k * (Real.sqrt (1 - p) : ℂ)) else 0, ?_⟩
      intro i h'
      have hproj : ∀ (N : CMatrix (Fin D)),
          N i (S.lvl .zero h' u) = (N * S.pathProj .zero) i (S.lvl .zero h' u) := fun N => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl .zero h' u)]
        · simp [TC.Sectors.pathProj, TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_lvl]
        · intro j _ hj
          rcases S.lvl_or_unusedLvl j with ⟨x', h'', w', rfl⟩ | ⟨e, rfl⟩
          · simp only [TC.Sectors.pathProj, TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_lvl,
              Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, S.lvl_inj] at hj ⊢
            by_cases hx : x' = .zero ∧ h'' = h' ∧ w' = u
            · exact absurd (by simp [hx]) hj
            · rcases not_and_or.mp hx with h1 | h23
              · simp [h1, Ne.symm h1]
              · rcases not_and_or.mp h23 with h2 | h3
                · simp [h2, Ne.symm h2]
                · simp [h3, Ne.symm h3]
          · simp [TC.Sectors.pathProj, TC.Sectors.coreOp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hA_ret : flipWire S .one .zero f (gate2 θ.U) 1 u₀ v₀ * S.pathProj .zero = 0 := by
        simp only [flipWire, TC.Sectors.pathProj, Finset.sum_mul]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.zero TC.Path.one TC.Path.zero (by decide),
          TC.Sectors.coreOp_zero_left]
      have hB_out := flipWire_mul_flipWire_of_ne S (by decide : TC.Path.one ≠ TC.Path.zero)
        .zero .one f g (fun h => (gate2 θ.G h)ᴴ) 1 1 1 v₀ u₀ v₁ u₁
      have hprod :
          flipWire S .one .zero g (gate2 θ.V) (gate2 θ.G) u₁ v₁ *
            flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v₀ u₀ =
          if v₁ = v₀ then flipWire S .zero .zero (f + g) (gate2 θ.V) 1 u₁ u₀ else 0 := by
        simp only [flipWire, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        by_cases hvv : v₁ = v₀
        · subst hvv; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single (h + f)]
          · rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
              Matrix.single_mul_single_same, mul_one, add_assoc]
            congr 1; simp only [Matrix.mul_assoc, Pi.one_apply, Matrix.mul_one]
            rw [← Matrix.mul_assoc (gate2 θ.G (h + f)), gate2_mul_conjTranspose, Matrix.one_mul,
              Matrix.single_mul_single_same, mul_one]
          · intro h₁ _ hh₁
            rw [TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne (1 : ℂ) (h₁ + g) h₁ (h + f) hh₁,
              TC.Sectors.coreOp_zero_mid]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [if_neg hvv]
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h₁ _ => ?_
          by_cases hh : h₁ = h + f
          · subst hh
            rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
              Matrix.single_mul_single_same, mul_one]
            simp only [Matrix.mul_assoc, Pi.one_apply, Matrix.mul_one]
            rw [← Matrix.mul_assoc (gate2 θ.G (h + f)), gate2_mul_conjTranspose, Matrix.one_mul,
              Matrix.single_mul_single_of_ne (1 : ℂ) u₁ v₁ v₀ hvv, Matrix.mul_zero,
              TC.Sectors.coreOp_zero_right]
          · rw [TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne (1 : ℂ) (h₁ + g) h₁ (h + f) hh,
              TC.Sectors.coreOp_zero_mid]
      have hcorr : (wtCorrTarget S false θ)ᴴ *
            flipWire S .zero .zero (f + g) (gate2 θ.V) 1 u₁ u₀ =
          flipWire S .zero .zero (f + g) (fun _ => 1) 1 u₁ u₀ := by
        rw [hwt_adj, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
          wtRot_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ TC.Path.zero),
          ← wtRot_one S .one,
          wtRot_mul_flipWire_of_ne S (by decide : TC.Path.one ≠ TC.Path.zero),
          show S.unusedProj * flipWire S .zero .zero (f + g) (gate2 θ.V) 1 u₁ u₀ = 0 by
            simp only [flipWire, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp,
              Finset.sum_const_zero],
          add_zero, add_zero, add_zero, hfw_mul_left_aux]
        congr 1; funext h; exact conjTranspose_gate2_mul θ.V h
      have hfw_proj : flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v₀ u₀ * S.pathProj .zero =
          flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v₀ u₀ := by
        simp only [flipWire, TC.Sectors.pathProj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
          Matrix.mul_one]
      have hstep_eq : (wtCorrTarget S false θ)ᴴ * branchB2 S θ (.ord g u₁ v₁) *
            (branchA2 S p θ (.ord f u₀ v₀) * S.pathProj .zero) =
          (amp2 k * (amp2 k * (Real.sqrt (1 - p) : ℂ))) •
            ((wtCorrTarget S false θ)ᴴ *
              (flipWire S .one .zero g (gate2 θ.V) (gate2 θ.G) u₁ v₁ *
                flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v₀ u₀)) := by
        rw [branchA2, branchB2, Matrix.smul_mul, Matrix.add_mul, hA_ret, add_zero, Matrix.smul_mul,
          hfw_proj]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
          show flipWire S .zero .one g 1 1 v₁ u₁ *
              flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v₀ u₀ = 0 from hB_out,
          zero_add, smul_smul, Matrix.mul_assoc]
        congr 1; ring
      rw [hproj ((wtCorrTarget S false θ)ᴴ * branchB2 S θ (.ord g u₁ v₁) * branchA2 S p θ (.ord f u₀ v₀)),
        Matrix.mul_assoc, hstep_eq, hprod]
      by_cases hvv : v₁ = v₀
      · rw [if_pos hvv, hcorr]
        simp only [Matrix.smul_apply, smul_eq_mul, hfw_one_apply, hvv, true_and]
        by_cases hu : u = u₀ <;> by_cases hi : i = S.lvl .zero (h' + (f + g)) u₁ <;>
          simp [hu, hi, mul_assoc]
      · simp [hvv]
    | mark _ _ _ => refine ⟨.zero, 0, u, 0, fun _ _ => by simp [branchB2]⟩
    | bot =>
      refine ⟨.zero, 0, u, 0, fun _ _ => ?_⟩
      simp only [branchA2, branchB2, ← wtRot_one S .bot, Matrix.mul_assoc, Matrix.mul_smul,
        Matrix.mul_add, wtRot_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ TC.Path.one),
        wtRot_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ TC.Path.zero),
        smul_zero, add_zero, Matrix.mul_zero, Matrix.zero_apply, ite_self]
    | unused =>
      refine ⟨.zero, 0, u, 0, fun _ _ => ?_⟩
      have h0 : ∀ (x y : TC.Path) (R : Fin 2 → CMatrix (TC.Dat k)) (c d : TC.Dat k),
          S.unusedProj * flipWire S x y f R 1 c d = 0 := fun x y R c d => by
        simp only [flipWire, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp,
          Finset.sum_const_zero]
      simp only [branchA2, branchB2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add,
        h0, smul_zero, add_zero, Matrix.mul_zero, Matrix.zero_apply, ite_self]
  | mark f u₀ v₀ =>
    cases b with
    | ord g u₁ v₁ =>
      refine ⟨.zero, 0, u, 0, fun _ _ => ?_⟩
      have h1 := flipWire_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ TC.Path.zero)
        .zero .one f g (gate2 θ.W) 1 1 1 v₀ u₀ v₁ u₁
      have h2 := flipWire_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ TC.Path.one)
        .zero .zero f g (gate2 θ.W) 1 (gate2 θ.V) (gate2 θ.G) v₀ u₀ u₁ v₁
      simp only [branchA2, branchB2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_mul, h1, h2, add_zero, smul_zero, Matrix.mul_zero, Matrix.zero_apply, ite_self]
    | mark _ _ _ => refine ⟨.zero, 0, u, 0, fun _ _ => by simp [branchB2]⟩
    | bot =>
      refine ⟨.bot, f, v₀, if u = u₀ then amp2 k * (Real.sqrt p : ℂ) else 0, fun i h' => ?_⟩
      have hB : S.pathProj .bot * flipWire S .zero .bot f (gate2 θ.W) 1 v₀ u₀ =
          flipWire S .zero .bot f (gate2 θ.W) 1 v₀ u₀ := by
        rw [← wtRot_one S .bot, hfw_mul_left_aux]; congr 1; funext h; exact Matrix.one_mul _
      have hcorr : (wtCorrTarget S false θ)ᴴ * flipWire S .zero .bot f (gate2 θ.W) 1 v₀ u₀ =
          flipWire S .zero .bot f (fun _ => 1) 1 v₀ u₀ := by
        rw [hwt_adj, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
          wtRot_mul_flipWire_of_ne S (by decide : TC.Path.zero ≠ TC.Path.bot),
          ← wtRot_one S .one,
          wtRot_mul_flipWire_of_ne S (by decide : TC.Path.one ≠ TC.Path.bot),
          show S.unusedProj * flipWire S .zero .bot f (gate2 θ.W) 1 v₀ u₀ = 0 by
            simp only [flipWire, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp,
              Finset.sum_const_zero],
          zero_add, add_zero, add_zero, hfw_mul_left_aux]
        congr 1; funext h; exact conjTranspose_gate2_mul θ.W h
      rw [branchA2, branchB2, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, hB, hcorr]
      simp only [Matrix.smul_apply, smul_eq_mul, hfw_one_apply]
      by_cases hu : u = u₀ <;> by_cases hi : i = S.lvl .bot (h' + f) v₀ <;> simp [hu, hi]
    | unused =>
      refine ⟨.zero, 0, u, 0, fun _ _ => ?_⟩
      have h0 : S.unusedProj * flipWire S .zero .bot f (gate2 θ.W) 1 v₀ u₀ = 0 := by
        simp only [flipWire, Finset.mul_sum, TC.Sectors.unusedProj_mul_coreOp, Finset.sum_const_zero]
      simp only [branchA2, branchB2, Matrix.mul_assoc, Matrix.mul_smul, h0, smul_zero,
        Matrix.mul_zero, Matrix.zero_apply, ite_self]
  | bot =>
    refine ⟨.zero, 0, u, 0, fun i h' => ?_⟩
    simp only [branchA2, Matrix.mul_apply, ite_self]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases S.lvl_or_unusedLvl j with ⟨x', h'', w', rfl⟩ | ⟨e, rfl⟩
    · simp [TC.Sectors.pathProj, TC.Sectors.coreOp, TC.Sectors.blockOp_apply_lvl_lvl,
        Matrix.single_apply]
    · simp [TC.Sectors.pathProj, TC.Sectors.coreOp]
  | unused =>
    refine ⟨.zero, 0, u, 0, fun i h' => ?_⟩
    simp only [branchA2, Matrix.mul_apply, ite_self]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases S.lvl_or_unusedLvl j with ⟨x', h'', w', rfl⟩ | ⟨e, rfl⟩
    · simp [TC.Sectors.unusedProj, TC.Sectors.blockOp_apply_lvl_lvl]
    · simp [TC.Sectors.unusedProj, TC.Sectors.blockOp_apply_unusedLvl_lvl]

private theorem idealBranch_apply_false {k D : ℕ} (S : TC.Sectors k D) {p : ℝ}
    (θ : Theta2 k) (ab : Lab2 k × Lab2 k) (x : (Fin 2 × Fin D) × Ref k) :
    ((wtCorr S false θ)ᴴ *ᵥ idealBranch (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) ab)
        x =
      if x.1.1 = 0 ∧ x.2.1 = 0 then
        (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ *
          ((wtCorrTarget S false θ)ᴴ * branchB2 S θ ab.2 * branchA2 S p θ ab.1)
            x.1.2 (S.lvl .zero x.2.2.2 x.2.2.1)
      else 0 := by
  rcases x with ⟨⟨C, i⟩, ⟨c, ⟨r, h'⟩⟩⟩
  rw [idealBranch, Matrix.mulVec_mulVec]
  have hmat : (wtCorr S false θ)ᴴ *
        (switchKrausFull (TC.krausOf (boxA2 S p 0 0 0 θ) ab.1) (TC.krausOf (boxB2 S θ) ab.2) ⊗ₖ
          (1 : CMatrix (Ref k))) =
      ((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
          ((wtCorrTarget S false θ)ᴴ * branchB2 S θ ab.2 * branchA2 S p θ ab.1) +
        (1 - Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ
          (branchA2 S p θ ab.1 * branchB2 S θ ab.2)) ⊗ₖ
        (1 : CMatrix (Ref k)) := by
    rw [boxA2_tau_zero, TC.krausOf_stine, krausOf_boxB2, wtCorr, wtCorrOut, orderCtrl,
      wtAtCtrl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp [switchKrausFull, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_assoc,
        Matrix.one_apply]
  rw [hmat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  by_cases hCc : C = 0 ∧ c = 0
  · rcases hCc with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte, basisInput_apply, orderCtrl, Bool.false_eq_true,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.sub_apply,
      Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, sub_self]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp only [↓reduceIte, one_mul, targetVec_apply]
      rw [Finset.sum_eq_single (S.lvl .zero h' r)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro c' _ hc'; simp [hc']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hCc]
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [basisInput_apply, orderCtrl, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : c' = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have hCne : C ≠ 0 := fun h => hCc ⟨h, rfl⟩
      simp [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.sub_apply,
        hCne, Ne.symm hCne]
    · have h0' : ¬(c' = 0 ∧ c = 0) := h0
      simp [h0']

end LCTableGAAux

section CorrAndDeriv

variable {k D : ℕ}

/-- `wtCorr S false θ` is unitary (LC D7). -/
theorem tableCorr_mem_unitaryGroup (S : TC.Sectors k D) (θ : Theta2 k) :
    wtCorr S false θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hT : wtCorrTarget S false θ * (wtCorrTarget S false θ)ᴴ = 1 := by
    rw [LCTableGAAux.wtCorrTarget_false_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, LCTableGAAux.wtRot_conjTranspose, LCTableGAAux.wtRot_conjTranspose,
      TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj]
    simp only [Matrix.add_mul, Matrix.mul_add, LCTableGAAux.wtRot_mul_wtRot,
      LCTableGAAux.wtRot_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ TC.Path.one),
      LCTableGAAux.wtRot_mul_pathProj_of_ne S (by decide : TC.Path.bot ≠ TC.Path.one),
      LCTableGAAux.pathProj_mul_wtRot_of_ne S (by decide : TC.Path.one ≠ TC.Path.zero),
      LCTableGAAux.pathProj_mul_wtRot_of_ne S (by decide : TC.Path.one ≠ TC.Path.bot),
      LCTableGAAux.wtRot_mul_unusedProj, LCTableGAAux.unusedProj_mul_wtRot,
      TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
      TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
      ↓reduceIte, (by decide : ¬TC.Path.zero = TC.Path.bot),
      (by decide : ¬TC.Path.bot = TC.Path.zero), add_zero, zero_add]
    have hV : wtRot S .zero (fun h => gate2 θ.V h * (gate2 θ.V h)ᴴ) = S.pathProj .zero := by
      rw [← LCTableGAAux.wtRot_one S .zero]
      congr 1; funext h; exact gate2_mul_conjTranspose θ.V h
    have hW : wtRot S .bot (fun h => gate2 θ.W h * (gate2 θ.W h)ᴴ) = S.pathProj .bot := by
      rw [← LCTableGAAux.wtRot_one S .bot]
      congr 1; funext h; exact gate2_mul_conjTranspose θ.W h
    rw [hV, hW]
    have hsum := S.pathProj_three_add_unusedProj
    rw [← hsum]; abel
  have hout : wtCorrOut S false θ * (wtCorrOut S false θ)ᴴ = 1 := by
    rw [wtCorrOut, orderCtrl, wtAtCtrl]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_add,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_single, star_one]
    have hp : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      rw [Matrix.single_mul_single_same, mul_one]
    have hq1 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
    have hq2 : (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
    have hq3 : (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
        1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hq2, sub_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hp, hq1, hq2, hq3,
      Matrix.zero_kronecker, add_zero, zero_add, hT, Matrix.mul_one, ← Matrix.add_kronecker,
      add_sub_cancel, Matrix.one_kronecker_one]
  rw [wtCorr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hout, Matrix.mul_one, Matrix.one_kronecker_one]

theorem continuous_tableCorr (S : TC.Sectors k D) : Continuous (wtCorr S false) := by
  have hV : ∀ h : Fin 2, Continuous fun θ : Theta2 k => gate2 θ.V h :=
    fun h => LCTableGAAux.continuous_gate2_proj continuous_snd.fst h
  have hW : ∀ h : Fin 2, Continuous fun θ : Theta2 k => gate2 θ.W h :=
    fun h => LCTableGAAux.continuous_gate2_proj continuous_snd.snd h
  have htarget : Continuous (wtCorrTarget S false) := by
    unfold wtCorrTarget wtRot
    exact ((continuous_finsetSum _ fun h _ => LCTableGAAux.continuous_coreOp_data S _ _ (hV h)).add
      (continuous_finsetSum _ fun h _ => LCTableGAAux.continuous_coreOp_data S _ _ (hW h))).add
      continuous_const
  exact LCTableGAAux.continuous_kron_const
    ((LCTableGAAux.continuous_const_kron _ htarget).add continuous_const) (1 : CMatrix (Ref k))

/-- **Derivative of `wtCorr S false` along `vFlow2 H`** (LC D9, C44):
`∂_{V, H} C_first = C_first (i Z_h K_H)` at `t = 0`, entrywise. -/
theorem hasDerivAt_tableCorr_vFlow2 (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k)
    (i j : (Fin 2 × Fin D) × Ref k) :
    HasDerivAt (fun t : ℝ => wtCorr S false (vFlow2 H t θ) i j)
      ((wtCorr S false θ * (Complex.I • (outZh S * tableVGen S H))) i j) 0 := by
  let B0 : CMatrix ((Fin 2 × Fin D) × Ref k) :=
    wtCorr S false θ *
      (((Matrix.single (0 : Fin 2) 0 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ
        (1 : CMatrix (Ref k)))
  let B1 : CMatrix ((Fin 2 × Fin D) × Ref k) :=
    wtCorr S false θ * (Complex.I • (outZh S * tableVGen S H))
  have htarget : ∀ t : ℝ,
      wtCorrTarget S false (vFlow2 H t θ) =
        wtCorrTarget S false θ +
          ((Real.cos t - 1 : ℝ) : ℂ) • (wtCorrTarget S false θ * S.pathProj .zero) +
          ((Real.sin t : ℝ) : ℂ) •
            (wtCorrTarget S false θ *
              (Complex.I • (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H)))) := by
    intro t
    have hV : wtRot S .zero (gate2 (vFlow2 H t θ).V) =
        (Real.cos t : ℂ) • wtRot S .zero (gate2 θ.V) +
          ((Real.sin t : ℂ) * Complex.I) •
            (wtRot S .zero (gate2 θ.V) *
              (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H))) := by
      have hget : ∀ h : Fin 2, gate2 (vFlow2 H t θ).V h =
          (Real.cos t : ℂ) • gate2 θ.V h +
            ((Real.sin t : ℂ) * Complex.I) • (gate2 θ.V h * ((flowSign h : ℂ) • pauli H)) := by
        intro h
        change ((pauliRightFlow H t θ.V).get h : CMatrix (TC.Dat k)) = _
        rw [pauliRightFlow, rightFlow_get, Matrix.UnitaryGroup.mul_val, coe_pexpU,
          LCTableGAAux.pexp_flowSign_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_one, ← gate2]
        congr 1; rw [Matrix.mul_smul, smul_smul]; congr 1; ring
      rw [wtRot]
      simp_rw [hget, TC.Sectors.coreOp_add_right, TC.Sectors.coreOp_smul_right,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      congr 1
      rw [LCTableGAAux.Zh_mul_coreOp_one, wtRot, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
      rw [Finset.mul_sum, Finset.sum_eq_single h]
      · simp only [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
          mul_one, TC.Sectors.coreOp_smul_right]
      · intro h' _ hh'
        rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne (1 : ℂ) h h h' (Ne.symm hh'),
          TC.Sectors.coreOp_zero_mid, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    have hkill_Z : (wtRot S .bot (gate2 θ.W) + (S.pathProj .one + S.unusedProj)) *
        (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H)) = 0 := by
      rw [LCTableGAAux.Zh_mul_coreOp_one, Matrix.add_mul, Matrix.add_mul]
      have h1 : wtRot S .bot (gate2 θ.W) *
          (∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (pauli H)) = 0 := by
        simp only [wtRot, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
        rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.bot TC.Path.bot TC.Path.zero (by decide),
          TC.Sectors.coreOp_zero_left, smul_zero]
      have h2 : S.pathProj .one *
          (∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (pauli H)) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [TC.Sectors.pathProj, Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.one TC.Path.one TC.Path.zero (by decide),
          TC.Sectors.coreOp_zero_left, smul_zero]
      have h3 : S.unusedProj *
          (∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (pauli H)) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [Matrix.mul_smul, TC.Sectors.unusedProj_mul_coreOp, smul_zero]
      rw [h1, h2, h3, add_zero, add_zero]
    have hkill_P : (wtRot S .bot (gate2 θ.W) + (S.pathProj .one + S.unusedProj)) *
        S.pathProj .zero = 0 := by
      rw [Matrix.add_mul, Matrix.add_mul,
        LCTableGAAux.wtRot_mul_pathProj_of_ne S (by decide : TC.Path.bot ≠ TC.Path.zero),
        S.pathProj_mul_pathProj_of_ne (by decide : TC.Path.one ≠ TC.Path.zero),
        TC.Sectors.unusedProj_mul_pathProj, add_zero, add_zero]
    have hVP : wtRot S .zero (gate2 θ.V) * S.pathProj .zero = wtRot S .zero (gate2 θ.V) := by
      rw [← LCTableGAAux.wtRot_one S .zero, LCTableGAAux.wtRot_mul_wtRot, if_pos rfl]
      congr 1; funext h; exact Matrix.mul_one _
    rw [LCTableGAAux.wtCorrTarget_false_eq, LCTableGAAux.wtCorrTarget_false_eq]
    change wtRot S .zero (gate2 (vFlow2 H t θ).V) + wtRot S .bot (gate2 θ.W) +
        (S.pathProj .one + S.unusedProj) = _
    simp only [hV, add_assoc, Matrix.add_mul, hVP, hkill_P, hkill_Z, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul, smul_smul]
    abel
  have hcorr : ∀ t : ℝ,
      wtCorr S false (vFlow2 H t θ) =
        wtCorr S false θ + ((Real.cos t - 1 : ℝ) : ℂ) • B0 + ((Real.sin t : ℝ) : ℂ) • B1 := by
    intro t
    have hp : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      rw [Matrix.single_mul_single_same, mul_one]
    have hq : (1 - Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
    have hB0 : B0 = ((Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) ⊗ₖ
        (wtCorrTarget S false θ * S.pathProj .zero)) ⊗ₖ (1 : CMatrix (Ref k)) := by
      simp only [B0, wtCorr, wtCorrOut, orderCtrl, wtAtCtrl, Bool.false_eq_true, ↓reduceIte,
        Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hp, hq, Matrix.zero_kronecker, add_zero]
    have hB1 : B1 = ((Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) ⊗ₖ
        (wtCorrTarget S false θ *
          (Complex.I • (S.Zh * S.coreOp (Matrix.single .zero .zero 1) 1 (pauli H))))) ⊗ₖ
        (1 : CMatrix (Ref k)) := by
      simp only [B1, wtCorr, wtCorrOut, orderCtrl, wtAtCtrl, Bool.false_eq_true, ↓reduceIte,
        outZh, tableVGen, Matrix.smul_kronecker, Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul]
      rw [hp, hq, Matrix.zero_kronecker, add_zero]
    rw [hB0, hB1, wtCorr, wtCorr, wtCorrOut, wtCorrOut, orderCtrl, wtAtCtrl, wtAtCtrl, htarget t]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.kronecker_add, Matrix.add_kronecker,
      Matrix.kronecker_smul, Matrix.smul_kronecker, Complex.ofReal_sub, Complex.ofReal_one]
    abel
  have hf : (fun t : ℝ => wtCorr S false (vFlow2 H t θ) i j) =
      fun t : ℝ => wtCorr S false θ i j +
        ((Real.cos t - 1 : ℝ) : ℂ) * B0 i j +
        ((Real.sin t : ℝ) : ℂ) * B1 i j := by
    funext t; rw [hcorr t]; simp [Matrix.add_apply, Matrix.smul_apply]
  rw [hf]
  have hc : HasDerivAt (fun t : ℝ => ((Real.cos t - 1 : ℝ) : ℂ)) 0 0 := by
    have := ((Real.hasDerivAt_cos 0).sub_const 1).ofReal_comp
    simpa using this
  have hs : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) 1 0 := by
    have := (Real.hasDerivAt_sin 0).ofReal_comp
    simpa using this
  have hder := ((hasDerivAt_const (0 : ℝ) (wtCorr S false θ i j)).add (hc.mul_const (B0 i j))).add
    (hs.mul_const (B1 i j))
  exact hder.congr_deriv (by simp [B1])

/-- **C7 input for order `first` at `τ = 0`**: the ideal corrected output has no `-1` component
of `X_h X_{h'}`. -/
theorem tableCorr_ideal_parity (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : Theta2 k) :
    (wtCorr S false θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (wtCorr S false θ)ᴴ *
      idealOut (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ)
        (boxB2_iso S θ) (basisInput S false)).trace = 0 := by
  rw [ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  set ψ := idealBranch (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) ab
  set w := (wtCorr S false θ)ᴴ *ᵥ ψ
  have hinner :
      star ψ ⬝ᵥ ((wtCorr S false θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (wtCorr S false θ)ᴴ) *ᵥ ψ) =
        (2⁻¹ : ℂ) * (star w ⬝ᵥ ((1 - parityX S) *ᵥ w)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hw_star : star w = star ψ ᵥ* wtCorr S false θ := by
      simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hw_star]
  rw [hinner]
  suffices hfix : parityX S *ᵥ w = w by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, dotProduct_zero, mul_zero]
  have hw_eq : w = fun y : (Fin 2 × Fin D) × Ref k =>
      if y.1.1 = 0 ∧ y.2.1 = 0 then
        (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ *
          ((wtCorrTarget S false θ)ᴴ * branchB2 S θ ab.2 * branchA2 S p θ ab.1)
            y.1.2 (S.lvl .zero y.2.2.2 y.2.2.1)
      else 0 := funext (LCTableGAAux.idealBranch_apply_false S θ ab)
  rw [hw_eq]
  set M := (wtCorrTarget S false θ)ᴴ * branchB2 S θ ab.2 * branchA2 S p θ ab.1
  rw [show (fun y : (Fin 2 × Fin D) × Ref k =>
        if y.1.1 = 0 ∧ y.2.1 = 0 then
          (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ *
            M y.1.2 (S.lvl .zero y.2.2.2 y.2.2.1)
        else 0) =
      ∑ u : TC.Dat k, (fun y : (Fin 2 × Fin D) × Ref k =>
        if y.1.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 = u then
          (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ *
            M y.1.2 (S.lvl .zero y.2.2.2 u)
        else 0) by
    funext ⟨⟨C, i⟩, ⟨c, ⟨r₀, h₀⟩⟩⟩
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single r₀]
    · by_cases hCc : C = 0 ∧ c = 0 <;> simp [hCc]
    · intro u _ hu; simp [hu.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨x, δ, v, z, hxz⟩ := LCTableGAAux.wtCorrTarget_adj_mul_branchB2_branchA2 S p θ ab.1 ab.2 u
  have hfun : (fun y : (Fin 2 × Fin D) × Ref k =>
        if y.1.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 = u then
          (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ *
            M y.1.2 (S.lvl .zero y.2.2.2 u)
        else 0) =
      fun y : (Fin 2 × Fin D) × Ref k =>
        if y.1.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 = u ∧ y.1.2 = S.lvl x (y.2.2.2 + δ) v then
          (Real.sqrt (Fintype.card (TC.Dat k × Fin 2)) : ℂ)⁻¹ * z
        else 0 := by
    funext ⟨⟨C, i⟩, ⟨c, ⟨r, h'⟩⟩⟩
    by_cases h1 : C = 0 ∧ c = 0 ∧ r = u
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      simp only [true_and, ↓reduceIte, M, hxz i h', mul_ite, mul_zero]
    · have h2 : ¬(C = 0 ∧ c = 0 ∧ r = u ∧ i = S.lvl x (h' + δ) v) :=
        fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
      rw [if_neg h1, if_neg h2]
  rw [hfun]
  exact LCTableGAAux.parityX_mulVec_bell S x δ v u _

theorem continuous_dVB_v (S : TC.Sectors k D) (H : PIdx k) : Continuous (dVB_v S H) :=
  (LCTableGAAux.continuous_kron_const
    (LCTableGAAux.continuous_rotGen S .zero
      (fun h => LCTableGAAux.continuous_gate2_proj continuous_snd.fst h) (pauli H))
    (1 : CMatrix (Lab2 k))).matrix_mul (continuous_boxB2 S)

theorem continuous_dVA_g (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) : Continuous (dVA_g S p L) :=
  (LCTableGAAux.continuous_kron_const
    (LCTableGAAux.continuous_rotGen S .one
      (fun h => (LCTableGAAux.continuous_gate2_proj continuous_fst.fst h).matrix_conjTranspose)
      (pauli L)ᵀ)
    (1 : CMatrix (Lab2 k))).neg.matrix_mul (continuous_boxA2 S p 0 0 0)

theorem continuous_dVB_g (S : TC.Sectors k D) (L : PIdx k) : Continuous (dVB_g S L) :=
  (continuous_boxB2 S).matrix_mul
    (LCTableGAAux.continuous_rotGen S .one
      (fun h => (LCTableGAAux.continuous_gate2_proj continuous_fst.fst h).matrix_conjTranspose)
      (pauli L)ᵀ)

theorem hasDerivAt_boxB2_vFlow2_zero (S : TC.Sectors k D) (H : PIdx k) (θ : Theta2 k)
    (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxB2 S (vFlow2 H t θ) x y) (dVB_v S H θ x y) 0 := by
  simpa only [vFlow2_zero, id_eq] using hasDerivAt_boxB2_vFlow2 S H θ 0 x y

theorem hasDerivAt_boxA2_gFlow2_zero (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k)
    (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxA2 S p 0 0 0 (gFlow2 L t θ) x y) (dVA_g S p L θ x y) 0 := by
  simpa only [gFlow2_zero, id_eq] using hasDerivAt_boxA2_gFlow2 S p 0 0 0 L θ 0 x y

theorem hasDerivAt_boxB2_gFlow2_zero (S : TC.Sectors k D) (L : PIdx k) (θ : Theta2 k)
    (x : Fin D × Lab2 k) (y : Fin D) :
    HasDerivAt (fun t : ℝ => boxB2 S (gFlow2 L t θ) x y) (dVB_g S L θ x y) 0 := by
  simpa only [gFlow2_zero, id_eq] using hasDerivAt_boxB2_gFlow2 S L θ 0 x y

end CorrAndDeriv

/-! ### The `(V, G)` `ResponseSetting` and output test (`Mtest = W.Mfirst`) -/

section ResponseAndOutput

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- Variation index type for the combined `(V, G)`-variation in order `first`: `Sum.inl H`
(`H ≠ 0`) indexes the `V`-variation and `Sum.inr L` (all `L : PIdx k`) indexes the subtracted
`G`-variation. -/
abbrev VGIdx (k : ℕ) : Type := {H : PIdx k // H ≠ 0} ⊕ PIdx k

/-- Combined `(V, G)`-variation flow on `Theta2 k`. -/
def vgFlow : VGIdx k → ℝ → Theta2 k → Theta2 k
  | .inl H => vFlow2 H.1
  | .inr L => gFlow2 L

/-- **The `LCResponse.ResponseSetting` of the combined `(V, G)`-variation in order `first` at
`τ = 0`** (LC D9, C44): `v = W.vFirst`, `w = W.wFirst`, `Dv = W.DVG`, `Mtest = W.Mfirst`,
`Sig = outRefOp (parityZ S)`, with `K (.inr L) = 0` since `G` is absent from `wtCorr S false`. -/
def tableResponseSetting (W : WeightData S p P) :
    ResponseSetting (OmegaOut2 P k) (Theta2 k) (VGIdx k) where
  μ := haar2 k
  prob := inferInstance
  v := W.vFirst
  C θ := outRefOp P (Lab2 k) (Lab2 k) (wtCorr S false θ)
  C_unitary θ := LCErrorTestsAux.outRefOp_mem_unitaryGroup P (tableCorr_mem_unitaryGroup S θ)
  flow := vgFlow
  flow_mp := fun | .inl H => vFlow2_mp H.1 | .inr L => gFlow2_mp L
  flow_zero := fun | .inl H => vFlow2_zero H.1 | .inr L => gFlow2_zero L
  flow_add := fun | .inl H => vFlow2_add H.1 | .inr L => gFlow2_add L
  continuous_flow := fun | .inl H => continuous_vFlow2 H.1 | .inr L => continuous_gFlow2 L
  dv := fun | .inl H => W.dvV H.1 | .inr L => W.dvG L
  hasDerivAt_v := fun
    | .inl H, θ, ω =>
      hasDerivAt_final_flow P (φ := vFlow2 H.1) (VA := boxA2 S p 0 0 0) (VB := boxB2 S)
        (dVA := fun _ => (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ)) (dVB := dVB_v S H.1)
        (vFlow2_zero H.1)
        (fun x y => by simpa [boxA2_vFlow2] using hasDerivAt_const (0 : ℝ) (boxA2 S p 0 0 0 θ x y))
        (hasDerivAt_boxB2_vFlow2_zero S H.1 θ) (basisInput S false) ω
    | .inr L, θ, ω =>
      hasDerivAt_final_flow P (φ := gFlow2 L) (VA := boxA2 S p 0 0 0) (VB := boxB2 S)
        (dVA := dVA_g S p L) (dVB := dVB_g S L)
        (gFlow2_zero L) (hasDerivAt_boxA2_gFlow2_zero S p L θ)
        (hasDerivAt_boxB2_gFlow2_zero S L θ) (basisInput S false) ω
  K := fun | .inl H => outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H.1) | .inr _ => 0
  Zh := outRefOp P (Lab2 k) (Lab2 k) (outZh S)
  Zh' := outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
  XX := outRefOp P (Lab2 k) (Lab2 k) (parityX S)
  hasDerivAt_C := fun
    | .inl H, θ, ω, ω' => by
      have h := hasDerivAt_outRefOp P (hasDerivAt_tableCorr_vFlow2 S H.1 θ) ω ω'
      rwa [← outRefOp_mul, LCErrorTestsAux.outRefOp_smul, ← outRefOp_mul] at h
    | .inr L, θ, ω, ω' => by
      dsimp only [vgFlow]
      have hconst : (fun t : ℝ => outRefOp P (Lab2 k) (Lab2 k)
          (wtCorr S false (gFlow2 L t θ)) ω ω') =
          fun _ => outRefOp P (Lab2 k) (Lab2 k) (wtCorr S false θ) ω ω' := rfl
      rw [hconst, Matrix.mul_zero, smul_zero, Matrix.mul_zero, Matrix.zero_apply]
      exact hasDerivAt_const (0 : ℝ) _
  B := fun | .inl H => fun _ => lift P (W.BVsum H.1) | .inr L => fun _ => lift P (W.BGsum L)
  B_isHermitian := fun
    | .inl H, _ => by
      show (lift P (W.BVsum H.1))ᴴ = lift P (W.BVsum H.1)
      rw [lift_conjTranspose, (BVsum_isHermitian W H.1).eq]
    | .inr L, _ => by
      show (lift P (W.BGsum L))ᴴ = lift P (W.BGsum L)
      rw [lift_conjTranspose, (BGsum_isHermitian W L).eq]
  B_flow := fun | .inl _, _, _ => rfl | .inr _, _, _ => rfl
  continuous_v := TC.TCInterfacesAux.continuous_final_of_continuous P
    (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S) (basisInput S false)
  continuous_C := continuous_outRefOp P (continuous_tableCorr S)
  continuous_dv := fun
    | .inl H => continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
        continuous_const (continuous_dVB_v S H.1) (basisInput S false)
    | .inr L => continuous_derivFinal P (continuous_boxA2 S p 0 0 0) (continuous_boxB2 S)
        (continuous_dVA_g S p L) (continuous_dVB_g S L) (basisInput S false)
  continuous_B := fun | .inl _ => continuous_const | .inr _ => continuous_const
  Zh_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (outZh S))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (outZh S)
    rw [outRefOp_conjTranspose, (outZh_isHermitian S).eq]
  Zh_mul_self := by rw [outRefOp_mul, outZh_mul_self, LCErrorTestsAux.outRefOp_one]
  Zh'_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
    rw [outRefOp_conjTranspose, (refZh'_isHermitian k D).eq]
  Zh'_mul_self := by rw [outRefOp_mul, refZh'_mul_self, LCErrorTestsAux.outRefOp_one]
  XX_isHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (parityX S))ᴴ = outRefOp P (Lab2 k) (Lab2 k) (parityX S)
    rw [outRefOp_conjTranspose, (parityX_isHermitian S).eq]
  XX_mul_self := by rw [outRefOp_mul, parityX_mul_self, LCErrorTestsAux.outRefOp_one]
  K_isHermitian := fun
    | .inl H => by
      show (outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H.1))ᴴ =
        outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H.1)
      rw [outRefOp_conjTranspose, (tableVGen_isHermitian S H.1).eq]
    | .inr _ => Matrix.isHermitian_zero
  K_comm_Zh := fun
    | .inl H => by rw [outRefOp_mul, outRefOp_mul, tableVGen_comm_outZh S H.1]
    | .inr _ => by simp
  Zh_comm_Zh' := by rw [outRefOp_mul, outRefOp_mul, outZh_comm_refZh' S]
  Zh'_anticomm_XX := by
    rw [outRefOp_mul, outRefOp_mul, refZh'_anticomm_parityX S, LCBackwardAux.outRefOp_neg]
  Zh'_comm_C θ := by
    simp only [outRefOp_mul, wtCorr, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  B_comm_C := fun
    | .inl H, θ => (outRefOp_kron_one_mul_lift P (wtCorrOut S false θ) (W.BVsum H.1)).symm
    | .inr L, θ => (outRefOp_kron_one_mul_lift P (wtCorrOut S false θ) (W.BGsum L)).symm
  B_comm_Zh := fun
    | .inl H, _ => (outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (W.BVsum H.1)).symm
    | .inr L, _ => (outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (W.BGsum L)).symm
  B_comm_Zh' := fun
    | .inl H, _ => by
      rw [outRefOp_refZh'_eq_lift P, ← lift_mul, ← lift_mul, (indepH'_BVsum W H.1).comm_refEnvZh' P]
    | .inr L, _ => by
      rw [outRefOp_refZh'_eq_lift P, ← lift_mul, ← lift_mul, (indepH'_BGsum W L).comm_refEnvZh' P]
  B_comm_XX := fun
    | .inl H, _ => lift_mul_outRefOp_parityX P S ((indepH'_BVsum W H.1).comm_refEnvXh' P)
    | .inr L, _ => lift_mul_outRefOp_parityX P S ((indepH'_BGsum W L).comm_refEnvXh' P)
  B_comm_K := fun
    | .inl H, _ => by
      dsimp only; obtain ⟨T, hT⟩ := tableVGen_outOnly S H.1
      rw [hT, ← outRefOp_kron_one_mul_lift P T (W.BVsum H.1)]
    | .inr _, _ => by simp

@[simp] theorem tableResponseSetting_v (W : WeightData S p P) (θ : Theta2 k) :
    (tableResponseSetting W).v θ = W.vFirst θ := rfl

@[simp] theorem tableResponseSetting_w (W : WeightData S p P) (θ : Theta2 k) :
    (tableResponseSetting W).w θ = W.wFirst θ := rfl

theorem tableResponseSetting_Dv (W : WeightData S p P) (θ : Theta2 k) :
    (tableResponseSetting W).Dv θ = W.DVG θ := by
  unfold ResponseSetting.Dv WeightData.DVG WeightData.DV WeightData.DG
  rw [Fintype.sum_sum_type]
  congr 1
  exact (Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
    (fun H => by simp [Finset.mem_erase])
    (fun H => lift P (W.BVsum H) *ᵥ W.dvV H θ)).symm

theorem tableResponseSetting_Sig (W : WeightData S p P) :
    (tableResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  show outRefOp P (Lab2 k) (Lab2 k) (outZh S) * outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) =
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  rw [outRefOp_mul, outZh_mul_refZh' S]

private theorem mul_sandwich_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (O S : CMatrix α) (s : Finset ι) (M : ι → CMatrix α) (hO : O * Sᴴ = Sᴴ * O) :
    ∑ i ∈ s, O * (Sᴴ * M i * S) = Sᴴ * (∑ i ∈ s, O * M i) * S := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc O * (Sᴴ * M i * S) = (O * Sᴴ) * M i * S := by simp only [Matrix.mul_assoc]
    _ = Sᴴ * (O * M i) * S := by rw [hO]; simp only [Matrix.mul_assoc]

private theorem sum_slotsB_slotsA {L : ℕ} {α : Type*} [AddCommMonoid α]
    (pat : Fin L → Bool) (f : Fin L → Fin L → α) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin L => pat t = true),
        ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ (s : ℕ) < t), f s t =
      ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false),
        ∑ t ∈ Finset.univ.filter (fun t : Fin L => pat t = true ∧ (s : ℕ) < t), f s t := by
  have h1 :
      ∑ t ∈ Finset.univ.filter (fun t : Fin L => pat t = true),
          ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ (s : ℕ) < t), f s t =
        ∑ t : Fin L, ∑ s : Fin L,
          if pat s = false ∧ pat t = true ∧ (s : ℕ) < t then f s t else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : pat t = true
    · simp only [ht, true_and, ↓reduceIte, Finset.sum_filter]
    · simp [ht]
  have h2 :
      ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false),
          ∑ t ∈ Finset.univ.filter (fun t : Fin L => pat t = true ∧ (s : ℕ) < t), f s t =
        ∑ s : Fin L, ∑ t : Fin L,
          if pat s = false ∧ pat t = true ∧ (s : ℕ) < t then f s t else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : pat s = false
    · simp only [hs, true_and, ↓reduceIte, Finset.sum_filter]
    · simp [hs]
  rw [h1, h2, Finset.sum_comm]

private theorem mtest_slot_step {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {t : Fin P.L} (ht : P.pattern t = true) :
    ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BV H t) =
      W.compressOut fun r =>
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s *
              wtOrdSignEnv t) * W.Jref s r) * W.Jout t r *
            lift P (envToRefEnv (W.Est s t r))) := by
  let Slt := Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)
  let pre (r : Fin P.L → W.Sm) (s : Fin P.L) : CMatrix (OmegaOut2 P k) :=
    lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) * W.Jref s r)
  let body (r : Fin P.L → W.Sm) (H : PIdx k) : CMatrix (OmegaOut2 P k) :=
    ∑ s ∈ Slt, (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
      (pre r s * lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ)) *
        lift P (envToRefEnv (W.Est s t r))))
  have hbv : ∀ H : PIdx k, lift P (W.BV H t) = W.compressOut (fun r => body r H) := by
    intro H
    rw [WeightData.BV, if_pos ht, ← compressOut_lift]
    refine congrArg W.compressOut (funext fun r => ?_)
    rw [LCBackwardAAux.lift_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lift_smul, lift_smul]
    refine congrArg ((4 ^ k : ℂ)⁻¹ • ·) (congrArg ((4 : ℂ) • ·) ?_)
    rw [lift_mul, lift_mul, envToRefEnv_mul (W.Ui t r (pauli H)ᵀ), lift_mul]
    simp only [pre, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lift P (envToRefEnv _)), ← lift_mul]
  have hsum :
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BV H t) =
        ∑ r : Fin P.L → W.Sm,
          ∑ H ∈ Finset.univ.erase (0 : PIdx k),
            (wtOutRegs P S).op1 .out (pauli H) * ((W.sampOut r)ᴴ * body r H * W.sampOut r) := by
    calc ∑ H ∈ Finset.univ.erase (0 : PIdx k),
            (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BV H t)
        = ∑ H ∈ Finset.univ.erase (0 : PIdx k), ∑ r : Fin P.L → W.Sm,
            (wtOutRegs P S).op1 .out (pauli H) * ((W.sampOut r)ᴴ * body r H * W.sampOut r) :=
          Finset.sum_congr rfl fun H _ => by rw [hbv H, WeightData.compressOut, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [hsum, WeightData.compressOut]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcommS : ∀ H : PIdx k,
      (wtOutRegs P S).op1 .out (pauli H) * (W.sampOut r)ᴴ =
        (W.sampOut r)ᴴ * (wtOutRegs P S).op1 .out (pauli H) := fun H => by
    rw [WeightData.sampOut, lift_conjTranspose]
    exact (wtOutRegs_op1_out_comm_lift P S (pauli H) (W.sampRefEnv r)ᴴ).eq
  have hsand :
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (wtOutRegs P S).op1 .out (pauli H) * ((W.sampOut r)ᴴ * body r H * W.sampOut r) =
        (W.sampOut r)ᴴ *
          (∑ H ∈ Finset.univ.erase (0 : PIdx k),
            (wtOutRegs P S).op1 .out (pauli H) * body r H) * W.sampOut r := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    calc (wtOutRegs P S).op1 .out (pauli H) * ((W.sampOut r)ᴴ * body r H * W.sampOut r)
        = ((wtOutRegs P S).op1 .out (pauli H) * (W.sampOut r)ᴴ) * body r H * W.sampOut r := by
            simp only [Matrix.mul_assoc]
      _ = (W.sampOut r)ᴴ * ((wtOutRegs P S).op1 .out (pauli H) * body r H) * W.sampOut r := by
            rw [hcommS H]; simp only [Matrix.mul_assoc]
  rw [hsand]
  refine congrArg (fun M => (W.sampOut r)ᴴ * M * W.sampOut r) ?_
  change ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtOutRegs P S).op1 .out (pauli H) * ∑ s ∈ Slt, (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
        (pre r s * lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ)) *
          lift P (envToRefEnv (W.Est s t r)))) =
    ∑ s ∈ Slt, (4 : ℂ) • (pre r s * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))
  calc ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (wtOutRegs P S).op1 .out (pauli H) * ∑ s ∈ Slt, (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (pre r s * lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ)) *
              lift P (envToRefEnv (W.Est s t r))))
      = ∑ s ∈ Slt, ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (4 : ℂ) • ((4 ^ k : ℂ)⁻¹ •
            (pre r s * ((wtOutRegs P S).op1 .out (pauli H) *
              lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ))) *
              lift P (envToRefEnv (W.Est s t r)))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun H _ => ?_
          rw [Matrix.mul_smul, Matrix.mul_smul, smul_comm]
          refine congrArg ((4 : ℂ) • ·) (congrArg ((4 ^ k : ℂ)⁻¹ • ·) ?_)
          have hc := (wtOutRegs_op1_out_comm_lift P S (pauli H)
            (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
              W.Jref s r)).eq
          calc (wtOutRegs P S).op1 .out (pauli H) *
                  (pre r s * lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ)) *
                    lift P (envToRefEnv (W.Est s t r)))
              = ((wtOutRegs P S).op1 .out (pauli H) * pre r s) *
                  lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ)) *
                  lift P (envToRefEnv (W.Est s t r)) := by simp only [Matrix.mul_assoc]
            _ = pre r s * ((wtOutRegs P S).op1 .out (pauli H) *
                  lift P (envToRefEnv (W.Ui t r (pauli H)ᵀ))) *
                  lift P (envToRefEnv (W.Est s t r)) := by
                rw [hc]; simp only [pre, Matrix.mul_assoc]
    _ = ∑ s ∈ Slt, (4 : ℂ) • (pre r s * W.Jout t r * lift P (envToRefEnv (W.Est s t r))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.smul_sum, ← Finset.smul_sum]
          refine congrArg ((4 : ℂ) • ·) ?_
          rw [W.Jout_expand t r, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

set_option maxHeartbeats 800000 in
/-- **C44 Case 8 (output test identity)**: the output test `Mtest` of `tableResponseSetting W`
equals `W.Mfirst` (since `G` has generator `0` and `V` reconstructs `J_t(F)` by `W.Jout_expand`). -/
theorem tableResponseSetting_Mtest (W : WeightData S p P) (θ : Theta2 k) :
    (tableResponseSetting W).Mtest θ = W.Mfirst := by
  have hsum_eq : (tableResponseSetting W).Mtest θ =
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
        outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H) * lift P (W.BVsum H) := by
    unfold ResponseSetting.Mtest
    rw [Fintype.sum_sum_type]
    have hinr : ∑ L : PIdx k, (tableResponseSetting W).K (.inr L) *
        (tableResponseSetting W).B (.inr L) θ = 0 := by
      simp [tableResponseSetting]
    rw [hinr, add_zero]
    exact (Finset.sum_subtype (p := fun H : PIdx k => H ≠ 0) (Finset.univ.erase (0 : PIdx k))
      (fun H => by simp [Finset.mem_erase])
      (fun H => outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H) * lift P (W.BVsum H))).symm
  rw [hsum_eq, WeightData.Mfirst]
  have hfactor :
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H) * lift P (W.BVsum H) =
        outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) *
          ∑ H ∈ Finset.univ.erase (0 : PIdx k),
            (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BVsum H) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [outRefOp_tableVGen_eq_ctrlPathProj_mul_op1, Matrix.mul_assoc]
  rw [hfactor]
  refine congrArg (outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) * ·) ?_
  have hinner :
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BVsum H) =
        ∑ t ∈ slotsB P,
          ∑ H ∈ Finset.univ.erase (0 : PIdx k),
            (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BV H t) := by
    simp_rw [WeightData.BVsum, LCBackwardAAux.lift_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    simp only [slotsB, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [WeightData.BV, ht, lift]
  rw [hinner]
  have hstep : ∀ t ∈ slotsB P,
      ∑ H ∈ Finset.univ.erase (0 : PIdx k),
          (wtOutRegs P S).op1 .out (pauli H) * lift P (W.BV H t) =
        W.compressOut fun r =>
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s *
                wtOrdSignEnv t) * W.Jref s r) * W.Jout t r *
              lift P (envToRefEnv (W.Est s t r))) :=
    fun t ht => mtest_slot_step W (Finset.mem_filter.mp ht).2
  rw [Finset.sum_congr rfl hstep]
  simp only [WeightData.compressOut]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine congrArg (fun M => (W.sampOut r)ᴴ * M * W.sampOut r) ?_
  exact sum_slotsB_slotsA P.pattern fun s t =>
    (4 : ℂ) • (lift P (envToRefEnv (W.oEnv s r * W.oEnv t r * wtOrdSignEnv s * wtOrdSignEnv t) *
        W.Jref s r) * W.Jout t r * lift P (envToRefEnv (W.Est s t r)))

theorem table_Mfirst_isHermitian (W : WeightData S p P) : W.Mfirst.IsHermitian := by
  let θ : Theta2 k := ((1, 1), (1, 1))
  rw [← tableResponseSetting_Mtest W θ]
  show (∑ α : VGIdx k, (tableResponseSetting W).K α * (tableResponseSetting W).B α θ)ᴴ =
    ∑ α : VGIdx k, (tableResponseSetting W).K α * (tableResponseSetting W).B α θ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_mul, ((tableResponseSetting W).B_isHermitian α θ).eq,
    ((tableResponseSetting W).K_isHermitian α).eq, (tableResponseSetting W).B_comm_K α θ]

theorem table_parityZ_comm_Mfirst (W : WeightData S p P) :
    outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst =
      W.Mfirst * outRefOp P (Lab2 k) (Lab2 k) (parityZ S) := by
  let θ : Theta2 k := ((1, 1), (1, 1))
  set R := tableResponseSetting W
  rw [← tableResponseSetting_Mtest W θ, ← tableResponseSetting_Sig W]
  show (R.Zh * R.Zh') * (∑ α : VGIdx k, R.K α * R.B α θ) =
    (∑ α : VGIdx k, R.K α * R.B α θ) * (R.Zh * R.Zh')
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hKZh' : R.Zh' * R.K α = R.K α * R.Zh' := by
    cases α with
    | inl H =>
      obtain ⟨T, hT⟩ := tableVGen_outOnly S H.1
      show outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
            outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H.1) =
          outRefOp P (Lab2 k) (Lab2 k) (tableVGen S H.1) *
            outRefOp P (Lab2 k) (Lab2 k) (refZh' k D)
      simp only [outRefOp_mul, hT, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    | inr _ => simp [R, tableResponseSetting]
  calc (R.Zh * R.Zh') * (R.K α * R.B α θ)
      = R.Zh * (R.Zh' * R.K α) * R.B α θ := by simp only [Matrix.mul_assoc]
    _ = (R.Zh * R.K α) * (R.Zh' * R.B α θ) := by rw [hKZh']; simp only [Matrix.mul_assoc]
    _ = R.K α * (R.Zh * R.B α θ) * R.Zh' := by
        rw [← R.K_comm_Zh α, ← R.B_comm_Zh' α θ]; simp only [Matrix.mul_assoc]
    _ = (R.K α * R.B α θ) * (R.Zh * R.Zh') := by
        rw [← R.B_comm_Zh α θ]; simp only [Matrix.mul_assoc]

/-- The complex expectation `E ⟨w_first | Σ M_first | w_first⟩` equals `(W.aFirst : ℂ)` (because
`Σ M_first` is Hermitian). -/
theorem table_output_integral (W : WeightData S p P) :
    ∫ θ, star (W.wFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ) ∂(haar2 k) =
      (W.aFirst : ℂ) := by
  have hH : (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst).IsHermitian := by
    show (outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst)ᴴ = _
    rw [Matrix.conjTranspose_mul, (table_Mfirst_isHermitian W).eq, outRefOp_conjTranspose,
      (parityZ_isHermitian S).eq, table_parityZ_comm_Mfirst W]
  have hreal : ∀ θ,
      star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ) =
        ((star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ)).re : ℂ) := by
    intro θ
    set z := star (W.wFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ)
    have hconj : star z = z := by
      show star (star (W.wFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * W.Mfirst) *ᵥ W.wFirst θ)) = z
      rw [star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH.eq]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  exact (integral_congr_ae (Filter.Eventually.of_forall hreal)).trans integral_complex_ofReal

end ResponseAndOutput

end

end Indefinite.LC
