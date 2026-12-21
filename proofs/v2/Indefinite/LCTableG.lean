import Indefinite.LCTableGA

/-!
# Regime-2 cancellation table, `G`-variation cases 4–8 and `a_first_bound` (`LCTableG`)

Claim C44, cases 4–8 (LApp `[H32]`) of the cancellation table in order `first` at `τ = 0`:
* **Case 4 (`tableG_B_later`):** `G`-insertions at `B`-slots `t' > s` sum to `-i κ L_*(θ)`,
  cancelling `LCTableV.tableV_circuit = i κ L_*(θ)` exactly;
* **Case 5 (`tableG_B_earlier`):** `G`-insertions at `t' < s` vanish (by `x_s` in `W.BG L s`);
* **Case 6 (`tableG_A_other`):** `G†`-insertions at `A`-slots `i ≠ s` vanish (by `x_s` for
  `i < s` and by `x_i` in `∂_{G, L} S_i` for `s < i`, never using `Tr L = 0`, FL-22);
* **Case 7 (`tableG_A_same`):** same-slot `G†`-insertions at `A`-slots `i = s` cancel the two
  `x_s`'s and calibrate the fresh `v_s` trace to `1`, yielding `i κ T(θ)`;
* **Case 8 (`table`, `a_first_bound`, `a_first_bound_twoList`):** combining `LCTableV.tableV_circuit`
  with Cases 4–7 gives `⟨v_first(θ) | Z_{h'} 𝒟_{V, G} v_first(θ)⟩ = i κ T(θ)` (`table`), and
  eq. `(response)` on `tableResponseSetting W` (`LCTableGA`, `Mtest = W.Mfirst`) gives
  `|W.aFirst - (1 - 1 / 4^k) Re E T| ≤ 2 B √ε` (`a_first_bound`, `a_first_bound_twoList`).

Re-exports `Indefinite.LCTableGA` (and transitively `LCTableV`, `LCTableVA`).  Consumers
(`TCRegimeHigh`) import `Indefinite.LCTableG` only.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`), the cancellation table in order
`first` and `a_first = κ Re E T + O(b^{3/2} √ε)`; Appendix F (`sections/unequal.tex`), two-list
norm scale `C · b √β`.

**Plan.**  Tier C outline Part 5.3 (row `LCTableG`: imports `LCTableV`, LC C44 cases
4–8, `[H32]`, FL-22), Part 5.1 (row `TCRegimeHigh`); lower-bound outline D14, C44 (1.G and
2.D, cases 4–8), FL-21, FL-22 and §5.4 entry `LCTableG`; lower-bound appendix outline `[H32]`.

## Contents & conventions

* `dvGAt` (`dvG_eq_sum`), `slotOp_dVB_g_eq`, `tableG_B_later_term`, **`tableG_B_later`**,
  **`tableG_B_earlier`**, `krausOf_dVA_g_of_not_ord`, `branchA2_conjTranspose_mul_dVA_g_ord`,
  `fairSignDeriv_boxA2_dVA_g`, `centeredIns_dVA_g`, **`tableG_A_other`**, `Tθ_coeff_eq_compress_lt`,
  `slot_compress_G_calib`, **`tableG_A_same`**, `tableG_circuit`, **`table`**, `table_integral`,
  `a_first_bound_norm`, **`a_first_bound`**, **`a_first_bound_twoList`**.
* Every theorem holds for all `k : ℕ` (including `k = 0`), all `P.L`, and all `L : PIdx k`
  (including `L = 0`, FL-22).  `a_first_bound` uses `1 - 1 / (4 : ℝ) ^ k` (definitionally `HP.κ`)
  and general `W.normFirst ≤ B`, plugging directly into `LCOrders.eq_rotation_of_a_first`.

## Main lemmas and proof routes

The following five lemmas lead to `tableG_B_later`, `tableG_B_earlier`, `tableG_A_other`,
`tableG_circuit`, `table` and the `a_first_bound*` bounds.

1. `tableG_B_later_term`: rewrite `W.BG L s` via `BG_eq_prefixSL`, cancel backwards to `(t' : ℕ) + 1`
   (`cancel_backwards`, `suppLE_prefixSL`), peel off `midOp t'`, apply `slotOp_dVB_g_eq`, commute
   `liftRun (refEnvZh' * prefixSL W s L)` past `(slotOp t')ᴴ` (`slotOp_conjTranspose_mul_liftRun`),
   use `slotOp_adj_mul`, commute `blankProj t'` past `liftData` and absorb via
   `blankProj_mulVec_history`.
2. `branchA2_conjTranspose_mul_dVA_g_ord`: expand `dVA_g`, `boxA2_tau_zero`, `branchA2`, `flipWire`,
   `rotGen`, `S.conjTranspose_coreOp`, `S.coreOp_mul_coreOp`, `gate2_mul_conjTranspose`,
   `star (amp2 k) * amp2 k = (2 * 2^k)⁻¹`; path `.one` kills the return piece, leaving
   `h₁ = h + f + f'` and `single u v 1 * (pauli L)ᵀ * single v' u' 1 = (pauli L)ᵀ v v' • single u u' 1`.
3. `Tθ_coeff_eq_compress_lt`: duplicate `W.oEnv s r` (`oEnv_mul_self`), commute past `W.Jref s r`,
   apply `W.coin_average s`, absorb `wtOrdProjEnv s`, and shrink `univ.erase s` to `slotsLT P.L s`
   by `W.compressRefEnvSet_eq_of_subset`.
4. `slot_compress_G_calib`: entrywise at `m₁ = m₂`, `κ₁ s = κ₂ s = none`.  `Jref` + `Ds` forces
   `f = f'` with `Jref` independent of `(f, v)` (`USupp.dependsOnlyU`).  On the LHS, apply
   `branchA2_conjTranspose_mul_dVA_g_ord`, `flowSign f * flowSign (h + f) = flowSign h`, sum over
   `f` (`2`), and evaluate `(4^k)⁻¹ (2^k)⁻¹ ∑ L v v', (Rs * pauli L * Rs) v v' * (pauli L)ᵀ v v' =
   ((Rs).trace / 2^k)^2 = 1` (`pauli_twirl`, `W.trace_Rs`).  Match the RHS after summing `f` and `v`.
5. `tableG_A_same`: swap `∑ L` and `∑ s ∈ slotsA P`; rewrite `W.BG L s` (`BG_eq_prefixSL`,
   `prefixSL_eq_compress_lt`) and `W.Tθ θ` (`Tθ_coeff_eq_compress_lt`); cancel backwards to `s + 1`,
   cancel `midOp s`, commute `sampEnvSet (slotsLT P.L s) r` out of `slotOp s`, pull `(1 - (4^k)⁻¹)`
   out, and close with `slot_compress_G_calib`.

Private helpers go in the namespace `Indefinite.LC.LCTableGAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

namespace LCTableGAux

private theorem inner_mulVec_conj {m n : Type*} [Fintype m] [Fintype n]
    (M₁ M₂ : Matrix m n ℂ) (X : Matrix m m ℂ) (u v : n → ℂ) :
    star (M₁ *ᵥ u) ⬝ᵥ (X *ᵥ (M₂ *ᵥ v)) = star u ⬝ᵥ ((M₁ᴴ * X * M₂) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem runHist_insAt_of_le {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    (j : Fin P.L) (E : CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k)))
    (ψ : (Fin 2 × Fin D) × Ref k → ℂ) {t : ℕ} (ht : t ≤ (j : ℕ)) :
    runHist P VA VB (insAt P j E) ψ t = history P VA VB ψ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < P.L := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (ht.trans j.isLt.le)
    have hne : (⟨t, hlt⟩ : Fin P.L) ≠ j := fun h => by
      have : t = (j : ℕ) := congrArg Fin.val h; omega
    rw [runHist_succ P VA VB (insAt P j E) ψ hlt, insOps_of_eq_none P VA VB (insAt_of_ne P hne E),
      ih (Nat.le_of_succ_le ht), history_succ P VA VB ψ hlt]

private theorem blankProj_comm_liftData {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (j : Fin P.L) (G : CMatrix (Fin D)) :
    blankProj P (Ref k) (Lab2 k) (Lab2 k) j * liftData P (Ref k) (Lab2 k) (Lab2 k) G =
      liftData P (Ref k) (Lab2 k) (Lab2 k) G * blankProj P (Ref k) (Lab2 k) (Lab2 k) j := by
  ext ω₁ ω₂
  have hbp : ∀ a b : Omega P (Ref k) (Lab2 k) (Lab2 k),
      blankProj P (Ref k) (Lab2 k) (Lab2 k) j a b =
      if a = b then (if a.2.2 j = none then 1 else 0) else 0 := fun a b => by
    simp [blankProj, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, hbp, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [liftData, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hκ : ω₁.2 = ω₂.2
  · rw [hκ]; split_ifs <;> simp
  · simp [hκ]

private theorem krausOf_dVA_g_eq {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (L : PIdx k)
    (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (dVA_g S p L θ) l =
      -(rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) * branchA2 S p θ l := by
  ext x y
  rw [dVA_g, Matrix.neg_mul, Matrix.neg_mul]
  simp only [TC.krausOf_apply, Matrix.neg_apply]
  congr 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← TC.krausOf_apply (boxA2 S p 0 0 0 θ) l x' y, boxA2_tau_zero, TC.krausOf_stine]

private theorem rotGen_mul_flipWire_eq {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path)
    (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (hR : ∀ h, (R h)ᴴ * R h = 1)
    (K : CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    rotGen S y R K * flipWire S x y f R G a b =
      ∑ h : Fin 2, (Complex.I * (flowSign (h + f) : ℂ)) •
        S.coreOp (Matrix.single y x 1) (Matrix.single (h + f) h 1)
          (R (h + f) * K * Matrix.single a b 1 * G h) := by
  rw [rotGen, flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
    have hM : R (h + f) * K * (R (h + f))ᴴ * (R (h + f) * Matrix.single a b 1 * G h) =
        R (h + f) * K * Matrix.single a b 1 * G h := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R (h + f))ᴴ (R (h + f)), hR (h + f), Matrix.one_mul]
    rw [hM]
  · intro h' _ hh'
    rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne (1 : ℂ) h' h' (h + f) hh',
      TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem single_mul_mat_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : CMatrix ι) (a b c d : ι) :
    Matrix.single a b (1 : ℂ) * K * Matrix.single c d 1 = K b c • Matrix.single a d 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hj : j = d
  · rw [Finset.sum_eq_single c]
    · rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp only [Matrix.single_apply, hj, and_true, ↓reduceIte, mul_one]
        by_cases hi : i = a <;> simp [hi]
      · intro x _ hx
        simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg (by simp [Ne.symm hj]), mul_zero]
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hj]

private theorem flipWire_adj_mul_rotGen_mul_flipWire {k D : ℕ} (S : TC.Sectors k D)
    (x y : TC.Path) (f f' : Fin 2) (R : Fin 2 → CMatrix (TC.Dat k))
    (hR : ∀ h, (R h)ᴴ * R h = 1) (K : CMatrix (TC.Dat k)) (a b a' b' : TC.Dat k) :
    (flipWire S x y f R 1 a b)ᴴ * (rotGen S y R K * flipWire S x y f' R 1 a' b') =
      K a a' • ∑ h : Fin 2, (Complex.I * (flowSign (h + f') : ℂ)) •
        S.coreOp (Matrix.single x x 1) (Matrix.single (h + f + f') h 1)
          (Matrix.single b b' 1) := by
  have hL : (flipWire S x y f R 1 a b)ᴴ =
      ∑ h₁ : Fin 2, S.coreOp (Matrix.single x y 1) (Matrix.single h₁ (h₁ + f) 1)
        (Matrix.single b a 1 * (R (h₁ + f))ᴴ) := by
    simp only [flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Pi.one_apply,
      Matrix.mul_one]
  rw [hL, rotGen_mul_flipWire_eq S x y f' R 1 hR K a' b', Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hf_eq : h + f + f' + f = h + f' := by fin_cases h <;> fin_cases f <;> fin_cases f' <;> decide
  rw [Finset.sum_eq_single (h + f + f')]
  · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      hf_eq, Matrix.single_mul_single_same, mul_one, Pi.one_apply, Matrix.mul_one]
    have hd : Matrix.single b a 1 * (R (h + f'))ᴴ * (R (h + f') * K * Matrix.single a' b' 1) =
        K a a' • Matrix.single b b' 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R (h + f'))ᴴ (R (h + f')), hR (h + f'), Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single b a 1), single_mul_mat_mul_single]
    rw [hd, TC.Sectors.coreOp_smul_right, smul_comm]
  · intro h₁ _ hh₁
    have hne : h₁ + f ≠ h + f' := by
      intro heq
      apply hh₁
      fin_cases h <;> fin_cases f <;> fin_cases f' <;> fin_cases h₁ <;> simp_all
    rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne (1 : ℂ) h₁ (h₁ + f) (h + f') hne,
      TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem flipWire_adj_mul_flipWire_mul_pathZero_Zh {k D : ℕ} (S : TC.Sectors k D)
    (f : Fin 2) (G : Fin 2 → CMatrix (TC.Dat k)) (hG : ∀ h, G h * (G h)ᴴ = 1)
    (u v u' v' : TC.Dat k) :
    (flipWire S .zero .one f (fun h => (G h)ᴴ) 1 v u)ᴴ *
        (flipWire S .zero .one f (fun h => (G h)ᴴ) 1 v' u' * (S.pathProj .zero * S.Zh)) =
      if v = v' then
        ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u' 1)
      else 0 := by
  have hL : (flipWire S .zero .one f (fun h => (G h)ᴴ) 1 v u)ᴴ =
      ∑ h₁ : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₁ (h₁ + f) 1)
        (Matrix.single u v 1 * G (h₁ + f)) := by
    simp only [flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Pi.one_apply,
      Matrix.mul_one, Matrix.conjTranspose_conjTranspose]
  have hR : flipWire S .zero .one f (fun h => (G h)ᴴ) 1 v' u' * (S.pathProj .zero * S.Zh) =
      ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
          ((G (h + f))ᴴ * Matrix.single v' u' 1) := by
    have hP : S.pathProj .zero * S.Zh =
        ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
      have hz : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
          ∑ h : Fin 2, (flowSign h : ℂ) • Matrix.single h h (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, flowSign]
      rw [TC.Sectors.pathProj, TC.Sectors.Zh, TC.Sectors.coreOp_mul_qubitOp, Matrix.one_mul, hz,
        Fin.sum_univ_two, Fin.sum_univ_two, TC.Sectors.coreOp_add_mid]
      simp only [TC.Sectors.coreOp_smul_mid]
    rw [hP, flipWire, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single h]
    · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one, Pi.one_apply, Matrix.mul_one, Matrix.mul_one]
    · intro h' _ hh'
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne (1 : ℂ) (h + f) h h' (Ne.symm hh'),
        TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  by_cases hvv : v = v'
  · subst hvv
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h]
    · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one]
      congr 1; congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G (h + f)), hG (h + f), Matrix.one_mul,
        Matrix.single_mul_single_same, mul_one]
    · intro h₁ _ hh₁
      have hne : h₁ + f ≠ h + f := fun heq => by
        fin_cases h <;> fin_cases h₁ <;> fin_cases f <;> simp_all
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne (1 : ℂ) h₁ (h₁ + f) (h + f) hne,
        TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [if_neg hvv]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h₁ _ => ?_
    by_cases hh : h₁ = h
    · subst hh
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (G (h₁ + f)), hG (h₁ + f), Matrix.one_mul,
        Matrix.single_mul_single_of_ne (1 : ℂ) u v v' hvv, TC.Sectors.coreOp_zero_right, smul_zero]
    · have hne : h₁ + f ≠ h + f := fun heq => by
        fin_cases h <;> fin_cases h₁ <;> fin_cases f <;> simp_all
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne (1 : ℂ) h₁ (h₁ + f) (h + f) hne,
        TC.Sectors.coreOp_zero_mid, smul_zero]

private theorem refEnv_op1_ref_mul_envToRefEnv_apply {k L : ℕ}
    (A : CMatrix (TC.Dat k)) (B : CMatrix (Env2 L k))
    (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 L k) :
    ((wtRefEnvRegs L k).op1 .ref A * envToRefEnv B) (r₁, κ₁) (r₂, κ₂) =
      (wtRefDataLens k).op A r₁ r₂ * B κ₁ κ₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
  · rw [Finset.sum_eq_single κ₁]
    · simp [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, envToRefEnv, Matrix.kroneckerMap_apply]
    · intro κ _ hκ
      simp [wtRefEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (Ne.symm hκ)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr
    exact Finset.sum_eq_zero fun κ _ => by
      simp [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem wtEnvRegs_op1_slotOut {k L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k)) :
    (wtEnvRegs L k).op1 (.slotOut s) A =
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).op A := rfl

private theorem slotOutLens_set_eq {k L : ℕ} (s : Fin L) (κ : Env2 L k) (w : TC.Dat k) :
    (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).set κ w =
      Function.update κ s ((κ s).map fun x =>
        (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).set x w) := rfl

private theorem Jref_ord_eval {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k)
    (f f' : Fin 2) (u u' v v' : TC.Dat k) :
    W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl (.ord f u v))))
        (r₂, Function.update κ₂ s (some (Sum.inl (.ord f' u' v')))) =
      if f = f' ∧ v = v' then
        W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl (.ord 0 u 0))))
          (r₂, Function.update κ₂ s (some (Sum.inl (.ord 0 u' 0))))
      else 0 := by
  have hterm : ∀ H : PIdx k,
      ((wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.Ui s r (pauli H)ᵀ))
        (r₁, Function.update κ₁ s (some (Sum.inl (.ord f u v))))
        (r₂, Function.update κ₂ s (some (Sum.inl (.ord f' u' v')))) =
      if f = f' ∧ v = v' then
        ((wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.Ui s r (pauli H)ᵀ))
          (r₁, Function.update κ₁ s (some (Sum.inl (.ord 0 u 0))))
          (r₂, Function.update κ₂ s (some (Sum.inl (.ord 0 u' 0))))
      else 0 := by
    intro H
    have hU := W.Ui_uSupp s r (pauli H)ᵀ
    have hm : boxMask P s s = true := by simp [boxMask]
    rw [refEnv_op1_ref_mul_envToRefEnv_apply]
    by_cases hfv : f = f' ∧ v = v'
    · rcases hfv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, refEnv_op1_ref_mul_envToRefEnv_apply]
      congr 1
      by_cases hok : (∀ j : Fin P.L, boxMask P s j = false → κ₁ j = κ₂ j) ∧
          (∀ j : Fin P.L, boxMask P s j = true → j ≠ s → uSkel (κ₁ j) = uSkel (κ₂ j))
      · refine hU.dependsOnlyU _ _ _ _ ?_ ?_
        · intro j hj
          have hjs : j ≠ s := fun h => by subst h; rw [hm] at hj; cases hj
          simp [Function.update_of_ne hjs, hok.1 j hj]
        · intro j hj
          by_cases hjs : j = s
          · subst hjs
            simp [uSkel, uVal]
          · simp [Function.update_of_ne hjs, hok.2 j hj hjs]
      · have hz : ∀ (f₀ : Fin 2) (v₀ : TC.Dat k),
            W.Ui s r (pauli H)ᵀ
              (Function.update κ₁ s (some (Sum.inl (.ord f₀ u v₀))))
              (Function.update κ₂ s (some (Sum.inl (.ord f₀ u' v₀)))) = 0 := by
          intro f₀ v₀
          by_contra hne
          have hp := hU.preserve _ _ hne
          apply hok
          refine ⟨fun j hj => ?_, fun j hj hjs => ?_⟩
          · have hjs : j ≠ s := fun h => by subst h; rw [hm] at hj; cases hj
            simpa [Function.update_of_ne hjs] using hp.1 j hj
          · simpa [Function.update_of_ne hjs] using hp.2 j hj
        rw [hz f v, hz 0 0]
    · rw [if_neg hfv]
      have h0 : W.Ui s r (pauli H)ᵀ
          (Function.update κ₁ s (some (Sum.inl (.ord f u v))))
          (Function.update κ₂ s (some (Sum.inl (.ord f' u' v')))) = 0 := by
        by_contra hne
        have hp := (hU.preserve _ _ hne).2 s hm
        simp only [Function.update_self, uSkel, Option.some.injEq, Sum.inl.injEq,
          Lab2.ord.injEq] at hp
        exact hfv ⟨hp.1, hp.2.2⟩
      rw [h0, mul_zero]
  rw [W.Jref_expand s r]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hterm]
  by_cases hfv : f = f' ∧ v = v' <;> simp [hfv]

private theorem Jref_ord_nonord_left {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (s : Fin P.L) (r : Fin P.L → W.Sm) (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k)
    (l₁ l₂ : Lab2 k) (h1 : l₁.isOrd = true) (h2 : l₂.isOrd = false) :
    W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
        (r₂, Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
  rw [W.Jref_expand s r]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  suffices hz : ∀ H : PIdx k,
      ((wtRefEnvRegs P.L k).op1 .ref (pauli H) * envToRefEnv (W.Ui s r (pauli H)ᵀ))
        (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
        (r₂, Function.update κ₂ s (some (Sum.inl l₂))) = 0 by
    simp [hz]
  intro H
  have hU := W.Ui_uSupp s r (pauli H)ᵀ
  have hm : boxMask P s s = true := by simp [boxMask]
  rw [refEnv_op1_ref_mul_envToRefEnv_apply]
  have h0 : W.Ui s r (pauli H)ᵀ
      (Function.update κ₁ s (some (Sum.inl l₁)))
      (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
    by_contra hne
    have hp := (hU.preserve _ _ hne).2 s hm
    simp only [Function.update_self] at hp
    cases l₁ <;> cases l₂ <;> simp_all [Lab2.isOrd, uSkel]
  rw [h0, mul_zero]

private theorem op1_slotOut_ord_apply {k L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k))
    (κ₁ κ₂ : Env2 L k) (f₁ f₂ : Fin 2) (u₁ u₂ v₁ v₂ : TC.Dat k) :
    (wtEnvRegs L k).op1 (.slotOut s) A
        (Function.update κ₁ s (some (Sum.inl (.ord f₁ u₁ v₁))))
        (Function.update κ₂ s (some (Sum.inl (.ord f₂ u₂ v₂)))) =
      if (∀ j : Fin L, j ≠ s → κ₁ j = κ₂ j) ∧ f₁ = f₂ ∧ u₁ = u₂ then A v₁ v₂ else 0 := by
  have hget : ∀ (κ : Env2 L k) (f : Fin 2) (u v : TC.Dat k),
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).get
        (Function.update κ s (some (Sum.inl (.ord f u v)))) = some v := by
    intro κ f u v
    simp [TC.slotOutLens_get, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
  have hset : ∀ (κ : Env2 L k) (f : Fin 2) (u v w : TC.Dat k),
      (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).set
        (Function.update κ s (some (Sum.inl (.ord f u v)))) w =
        Function.update κ s (some (Sum.inl (.ord f u w))) := by
    intro κ f u v w
    funext j
    by_cases hj : j = s
    · subst hj
      simp [slotOutLens_set_eq, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
    · simp [slotOutLens_set_eq, Function.update_of_ne hj]
  rw [wtEnvRegs_op1_slotOut, TC.Lens.op_apply,
    TC.Lens.link_of_get (hget κ₁ f₁ u₁ v₁) (hget κ₂ f₂ u₂ v₂), hset]
  have hiff : Function.update κ₁ s (some (Sum.inl (.ord f₁ u₁ v₂))) =
        Function.update κ₂ s (some (Sum.inl (.ord f₂ u₂ v₂))) ↔
      (∀ j : Fin L, j ≠ s → κ₁ j = κ₂ j) ∧ f₁ = f₂ ∧ u₁ = u₂ := by
    constructor
    · intro h
      have hs := congrFun h s
      simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq, Lab2.ord.injEq] at hs
      refine ⟨fun j hj => by simpa [Function.update_of_ne hj] using congrFun h j, hs.1, hs.2.1⟩
    · rintro ⟨hother, rfl, rfl⟩
      funext j
      by_cases hj : j = s
      · subst hj; simp
      · simp [Function.update_of_ne hj, hother j hj]
  by_cases h : (∀ j : Fin L, j ≠ s → κ₁ j = κ₂ j) ∧ f₁ = f₂ ∧ u₁ = u₂
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (mt hiff.mp h), if_neg h]; rfl

private theorem op1_slotOut_inl_eq_zero_of_ord_ne {k L : ℕ} (s : Fin L) (A : CMatrix (TC.Dat k))
    (κ₁ κ₂ : Env2 L k) (l₁ l₂ : Lab2 k) (h1 : l₁.isOrd = true) (h2 : l₂.isOrd = false) :
    (wtEnvRegs L k).op1 (.slotOut s) A
        (Function.update κ₁ s (some (Sum.inl l₁)))
        (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
  rw [wtEnvRegs_op1_slotOut, TC.Lens.op_apply]
  have hl : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).link
      (Function.update κ₁ s (some (Sum.inl l₁)))
      (Function.update κ₂ s (some (Sum.inl l₂))) = none := by
    cases hlink : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).link
        (Function.update κ₁ s (some (Sum.inl l₁)))
        (Function.update κ₂ s (some (Sum.inl l₂))) with
    | none => rfl
    | some vw =>
      exfalso
      have hs := (TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful s)).mp hlink
      have hupd := congrFun hs.2 s
      cases l₁ <;> cases l₂ <;>
        simp_all [Lab2.isOrd, slotOutLens_set_eq, TC.HasData.outField, TC.Lens.sum, Lab2.vField]
  rw [hl]; rfl

private theorem wtOrdSignEnv_inl_apply {k L : ℕ} (s : Fin L) (κ₁ κ₂ : Env2 L k)
    (l₁ l₂ : Lab2 k) :
    wtOrdSignEnv s (Function.update κ₁ s (some (Sum.inl l₁)))
        (Function.update κ₂ s (some (Sum.inl l₂))) =
      if Function.update κ₁ s (some (Sum.inl l₁)) =
          Function.update κ₂ s (some (Sum.inl l₂)) then
        match l₁ with | .ord f _ _ => (flowSign f : ℂ) | _ => 0
      else 0 := by
  rw [wtOrdSignEnv_eq_diag s, wtEnvReg_diagonal_apply]
  split_ifs with h
  · simp only [Function.comp_apply, Function.update_self, ordSignKey]
    cases l₁ <;> simp [wtOrdPart]
  · rfl

private theorem wtOrdProjEnv_inl_apply {k L : ℕ} (s : Fin L) (κ₁ κ₂ : Env2 L k)
    (l₁ l₂ : Lab2 k) :
    wtOrdProjEnv s (Function.update κ₁ s (some (Sum.inl l₁)))
        (Function.update κ₂ s (some (Sum.inl l₂))) =
      if Function.update κ₁ s (some (Sum.inl l₁)) =
          Function.update κ₂ s (some (Sum.inl l₂)) then
        if l₁.isOrd then 1 else 0
      else 0 := by
  rw [wtOrdProjEnv_eq_diag s, wtEnvReg_diagonal_apply]
  by_cases h : Function.update κ₁ s (some (Sum.inl l₁)) =
      Function.update κ₂ s (some (Sum.inl l₂))
  · rw [if_pos h, if_pos h]
    simp only [Function.comp_apply, Function.update_self, ordSignKey]
    cases l₁ <;> simp [wtOrdPart, Lab2.isOrd]
  · rw [if_neg h, if_neg h]

private theorem sum_lab2_ord {k : ℕ} {α : Type*} [AddCommMonoid α] (g : Lab2 k → α)
    (h : ∀ l : Lab2 k, l.isOrd = false → g l = 0) :
    ∑ l : Lab2 k, g l = ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, g (.ord f u v) := by
  rw [Lab2.sum_univ]
  have h1 : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, g (.mark f u v) = 0 :=
    Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun v _ => h (.mark f u v) rfl
  rw [h1, h .bot rfl, h .unused rfl, add_zero, add_zero, add_zero]

private theorem star_sqrt_mul_self_real (x : ℝ) :
    star (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = ((Real.sqrt x ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]

private theorem star_amp2_mul_amp2_eq (k : ℕ) :
    star (amp2 k) * amp2 k = (2 * 2 ^ k : ℂ)⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  simp only [amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

private theorem sum_env_eq_sum_option {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (t : Fin L) (κ₀ : TC.Env L Lab) (f : TC.Env L Lab → ℂ)
    (hf : ∀ κ, Function.update κ t none ≠ Function.update κ₀ t none → f κ = 0) :
    ∑ κ : TC.Env L Lab, f κ = ∑ w : Option Lab, f (Function.update κ₀ t w) := by
  have hinj : Function.Injective (Function.update κ₀ t) := by
    intro w₁ w₂ h
    simpa using congrFun h t
  refine (Fintype.sum_of_injective (Function.update κ₀ t) hinj _ _ (fun κ hκ => ?_)
    (fun _ => rfl)).symm
  refine hf κ fun heq => hκ ⟨κ t, ?_⟩
  funext j
  by_cases hj : j = t
  · subst hj; simp
  · simpa [Function.update_of_ne hj] using (congrFun heq j).symm

private theorem keepsBlank_slotOp_mul_liftData {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (s : Fin P.L) (G : CMatrix (Fin D)) :
    KeepsBlank P s (slotOp P (Ref k) VA VB s * liftData P (Ref k) (Lab2 k) (Lab2 k) G) := by
  intro ψ hψ j hj
  rw [← Matrix.mulVec_mulVec]
  refine keepsBlank_slotOp P VA VB s (liftData P (Ref k) (Lab2 k) (Lab2 k) G *ᵥ ψ) ?_ j hj
  intro i hi
  rw [Matrix.mulVec_mulVec, blankProj_comm_liftData, ← Matrix.mulVec_mulVec, hψ i hi]

private theorem slotOp_adj_mul_liftRun_mul_slotOp_false {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB VA' VB' : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    {s : Fin P.L} (hs : P.pattern s = false)
    (Z : CMatrix (RefEnv2 P.L k))
    (ω₁ ω₂ : Omega P (Ref k) (Lab2 k) (Lab2 k)) :
    ((slotOp P (Ref k) VA VB s)ᴴ * liftRun P Z * slotOp P (Ref k) VA' VB' s) ω₁ ω₂ =
      if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.2 s = none ∧ ω₂.2.2 s = none then
        ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
          Z (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l₁)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l₂))) *
            ((TC.krausOf VA l₁)ᴴ * TC.krausOf VA' l₂) ω₁.1.1 ω₂.1.1
      else 0 := by
  rcases ω₁ with ⟨⟨x₁, m₁⟩, r₁, κ₁⟩
  rcases ω₂ with ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ (x' : Fin D) (m' : P.Mem) (r' : Ref k) (κ' : Env2 P.L k),
      (liftRun P Z * slotOp P (Ref k) VA' VB' s) ((x', m'), r', κ') ((x₂, m₂), r₂, κ₂) =
      if m' = m₂ ∧ κ₂ s = none then
        ∑ l₂ : Lab2 k,
          Z (r', κ') (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
            TC.krausOf VA' l₂ x' x₂
      else 0 := by
    intro x' m' r' κ'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hcond2 : m' = m₂ ∧ κ₂ s = none
    · rcases hcond2 with ⟨rfl, hκ₂⟩
      rw [if_pos ⟨rfl, hκ₂⟩, Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
          · have hκ_sum := sum_env_eq_sum_option s κ₂
              (fun κ'' => liftRun P Z ((x', m'), r', κ') ((x', m'), r₂, κ'') *
                slotOp P (Ref k) VA' VB' s ((x', m'), r₂, κ'') ((x₂, m'), r₂, κ₂))
              (fun κ'' hne => by
                dsimp only
                rw [slotOp_apply, if_neg]
                · exact mul_zero _
                · intro ⟨_, _, hupd⟩
                  exact hne (by rw [hupd]; simp [hκ₂]))
            rw [hκ_sum, Fintype.sum_option]
            have hnone : slotOp P (Ref k) VA' VB' s
                ((x', m'), r₂, Function.update κ₂ s none) ((x₂, m'), r₂, κ₂) = 0 := by
              rw [slotOp_apply]; simp
            have hinr : ∀ l₂ : Lab2 k, slotOp P (Ref k) VA' VB' s
                ((x', m'), r₂, Function.update κ₂ s (some (Sum.inr l₂))) ((x₂, m'), r₂, κ₂) = 0 := by
              intro l₂; rw [slotOp_apply]
              simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
            simp only [hnone, mul_zero, zero_add, Fintype.sum_sum_type, hinr,
              Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr rfl fun l₂ _ => ?_
            rw [liftRun_apply, if_pos rfl, slotOp_apply, if_pos ⟨rfl, rfl, by simp [hκ₂]⟩]
            simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
          · intro r'' _ hr''
            exact Finset.sum_eq_zero fun κ'' _ => by
              rw [slotOp_apply, if_neg (by intro ⟨_, hr, _⟩; exact hr'' hr), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro m'' _ hm''
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by
            rw [liftRun_apply, if_neg (fun h => hm'' (congrArg Prod.snd h).symm), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x'' _ hx''
        refine Finset.sum_eq_zero fun m'' _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by
          rw [liftRun_apply, if_neg (fun h => hx'' (congrArg Prod.fst h).symm), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hcond2]
      refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun m'' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
      by_cases hm : m' = m''
      · subst hm
        rw [slotOp_apply, if_neg, mul_zero]
        intro ⟨hm2, _, hupd⟩
        simp only at hm2 hupd
        exact hcond2 ⟨hm2, by rw [← hupd, Function.update_self]⟩
      · rw [liftRun_apply, if_neg (fun h => hm (congrArg Prod.snd h)), zero_mul]
  rw [Fintype.sum_prod_type]
  by_cases hcond : m₁ = m₂ ∧ κ₁ s = none ∧ κ₂ s = none
  · rcases hcond with ⟨rfl, hκ₁, hκ₂⟩
    have houter :
        ∑ x' : Fin D, ∑ m' : P.Mem, ∑ p' : Ref k × Env2 P.L k,
          (slotOp P (Ref k) VA VB s)ᴴ ((x₁, m₁), r₁, κ₁) ((x', m'), p') *
            (liftRun P Z * slotOp P (Ref k) VA' VB' s) ((x', m'), p') ((x₂, m₁), r₂, κ₂) =
        ∑ x' : Fin D, ∑ l₁ : Lab2 k,
          star (TC.krausOf VA l₁ x' x₁) *
            ∑ l₂ : Lab2 k,
              Z (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
                (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
                TC.krausOf VA' l₂ x' x₂ := by
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single m₁]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · have hκ_sum := sum_env_eq_sum_option s κ₁
            (fun κ' => (slotOp P (Ref k) VA VB s)ᴴ ((x₁, m₁), r₁, κ₁) ((x', m₁), r₁, κ') *
              (liftRun P Z * slotOp P (Ref k) VA' VB' s) ((x', m₁), r₁, κ') ((x₂, m₁), r₂, κ₂))
            (fun κ' hne => by
              dsimp only
              rw [Matrix.conjTranspose_apply, slotOp_apply, if_neg]
              · simp
              · intro ⟨_, _, hupd⟩; exact hne (by rw [hupd]; simp [hκ₁]))
          rw [hκ_sum, Fintype.sum_option]
          have hnone : (slotOp P (Ref k) VA VB s)ᴴ
              ((x₁, m₁), r₁, κ₁) ((x', m₁), r₁, Function.update κ₁ s none) = 0 := by
            rw [Matrix.conjTranspose_apply, slotOp_apply]; simp
          have hinr : ∀ l₁ : Lab2 k, (slotOp P (Ref k) VA VB s)ᴴ
              ((x₁, m₁), r₁, κ₁) ((x', m₁), r₁, Function.update κ₁ s (some (Sum.inr l₁))) = 0 := by
            intro l₁; rw [Matrix.conjTranspose_apply, slotOp_apply]
            simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
          simp only [hnone, zero_mul, zero_add, Fintype.sum_sum_type, hinr,
            Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Matrix.conjTranspose_apply, slotOp_apply, if_pos ⟨rfl, rfl, by simp [hκ₁]⟩,
            h1, if_pos ⟨rfl, hκ₂⟩]
          simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun κ' _ => by
            rw [Matrix.conjTranspose_apply, slotOp_apply,
              if_neg (by intro ⟨_, hr, _⟩; exact hr' hr), star_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m' _ hm'
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => by
          rw [Matrix.conjTranspose_apply, slotOp_apply,
            if_neg (by intro ⟨hm, _, _⟩; exact hm' hm), star_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [if_pos ⟨rfl, hκ₁, hκ₂⟩, houter]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => by ring
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
    by_cases h1c : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' s none = κ₁
    · rw [h1, if_neg, mul_zero]
      intro ⟨hm2, hκ₂⟩
      exact hcond ⟨h1c.1.symm.trans hm2, by rw [← h1c.2.2, Function.update_self], hκ₂⟩
    · rw [Matrix.conjTranspose_apply, slotOp_apply, if_neg h1c, star_zero, zero_mul]

end LCTableGAux

/-! ### Single-slot `G`-derivative vector -/

section DvGAt

variable {k D : ℕ}

/-- Single-slot `G`-derivative insertion vector at slot `j` in order `first` at `τ = 0`. -/
def dvGAt (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L : PIdx k) (j : Fin P.L) (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
    (insAt P j (slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) j)) (basisInput S false)

theorem dvG_eq_sum {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (L : PIdx k) (θ : Theta2 k) :
    W.dvG L θ = ∑ j : Fin P.L, dvGAt S p P L j θ :=
  rfl

end DvGAt

/-! ### Case 4 (`tableG_B_later`): `G`-insertion at `B`-slot `t' > s` -/

section Case4

variable {k D : ℕ}

/-- At a `B`-slot `t'`, the `G`-derivative slot operator factors as `S_{t'}` precomposed with the
input-side generator `rotGen S .one G† Lᵀ`. -/
theorem slotOp_dVB_g_eq (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L : PIdx k) {t' : Fin P.L} (ht' : P.pattern t' = true) (θ : Theta2 k) :
    slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) t' =
      slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t' *
        liftData P (Ref k) (Lab2 k) (Lab2 k)
          (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) := by
  ext ⟨⟨x', m'⟩, r', κ'⟩ ⟨⟨x, m⟩, r, κ⟩
  rw [Matrix.mul_apply, slotOp_apply]
  simp only [Fintype.sum_prod_type, slotOp_apply, liftData, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · cases hκ : κ' t' with
    | none => simp
    | some l =>
      cases l with
      | inl a => simp [TC.Protocol.slotKraus, ht']
      | inr b =>
        simp only [Option.elim_some, TC.Protocol.slotKraus, ht', TC.Protocol.boxKraus,
          Sum.elim_inr, TC.krausOf_apply, dVB_g, Matrix.mul_apply]
  · simp

/-- Single-term compression for Case 4 (`s < t'`, `A`-slot `s`, `B`-slot `t'`). -/
theorem tableG_B_later_term {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (L : PIdx k) {s t' : Fin P.L} (hs : P.pattern s = false) (ht' : P.pattern t' = true)
    (hst' : (s : ℕ) < t') (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
        dvGAt S p P L t' θ) =
      (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) *
        (star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t' : ℕ)) ⬝ᵥ
          ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L) *
            liftData P (Ref k) (Lab2 k) (Lab2 k)
              (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
            history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t' : ℕ))) := by
  unfold WeightData.vFirst dvGAt
  rw [BG_eq_prefixSL W L hs, lift_smul, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  set X := refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L
  have hX_lt : SuppLT (t' : ℕ) X :=
    ((suppLT_zero_kron_one P _).mono (Nat.zero_le _)).mul ((suppLE_prefixSL W s L).mono hst')
  rw [cancel_backwards P _ _ hA hB (hX_lt.mono (Nat.le_succ _))
    (fun _ _ => rfl) (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)
    (insLocal_insAt P (keepsBlank_slotOp P (dVA_g S p L θ) (dVB_g S L θ) t')) _ _]
  rw [runHist_succ P _ _ _ _ t'.isLt, runHist_succ P _ _ _ _ t'.isLt,
    insOps_of_eq_none P _ _ rfl, insOps_of_eq_some P _ _ (insAt_self P t' _),
    runHist_none, LCTableGAux.runHist_insAt_of_le P _ _ t' _ _ le_rfl,
    LCTableGAux.inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
    LCTableGAux.inner_mulVec_conj, slotOp_dVB_g_eq S p P L ht' θ,
    slotOp_conjTranspose_mul_liftRun P _ _ hX_lt le_rfl]
  congr 1
  have hmul :
      liftRun P X * (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t')ᴴ *
          (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t' *
            liftData P (Ref k) (Lab2 k) (Lab2 k)
              (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) =
        (liftRun P X *
          liftData P (Ref k) (Lab2 k) (Lab2 k)
            (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *
          blankProj P (Ref k) (Lab2 k) (Lab2 k) t' := by
    calc liftRun P X * (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t')ᴴ *
            (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t' *
              liftData P (Ref k) (Lab2 k) (Lab2 k)
                (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ))
        = liftRun P X *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t')ᴴ *
              slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) t') *
            liftData P (Ref k) (Lab2 k) (Lab2 k)
              (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = liftRun P X * blankProj P (Ref k) (Lab2 k) (Lab2 k) t' *
            liftData P (Ref k) (Lab2 k) (Lab2 k)
              (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) := by
          rw [slotOp_adj_mul P _ _ hA hB t']
      _ = (liftRun P X *
            liftData P (Ref k) (Lab2 k) (Lab2 k)
              (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *
            blankProj P (Ref k) (Lab2 k) (Lab2 k) t' := by
          rw [Matrix.mul_assoc, LCTableGAux.blankProj_comm_liftData, ← Matrix.mul_assoc]
  rw [hmul, ← Matrix.mulVec_mulVec, blankProj_mulVec_history P _ _ (basisInput S false) le_rfl]

/-- **C44, Case 4 (`tableG_B_later`)**: summing the `G`-insertions at `B`-slots `t' > s` over
`L`, `s ∈ slotsA P` and `t'` yields `-i κ L_*(θ)`, cancelling `LCTableV.tableV_circuit`. -/
theorem tableG_B_later {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    ∑ L : PIdx k, ∑ s ∈ slotsA P,
      ∑ t' ∈ Finset.univ.filter (fun t' : Fin P.L => P.pattern t' = true ∧ (s : ℕ) < t'),
        star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
            dvGAt S p P L t' θ) =
      -(Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Lstarθ θ) := by
  rw [Finset.sum_comm]
  have hswap : ∀ s ∈ slotsA P,
      ∑ L : PIdx k,
          ∑ t' ∈ Finset.univ.filter (fun t' : Fin P.L => P.pattern t' = true ∧ (s : ℕ) < t'),
            star (W.vFirst θ) ⬝ᵥ
              ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
                dvGAt S p P L t' θ) =
        -(1 - (4 ^ k : ℂ)⁻¹) *
          ∑ t' ∈ Finset.univ.filter (fun t' : Fin P.L => P.pattern t' = true ∧ (s : ℕ) < t'),
            (4 ^ k : ℂ)⁻¹ * ∑ L : PIdx k,
              star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t' : ℕ)) ⬝ᵥ
                ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) * prefixSL W s L) *
                  liftData P (Ref k) (Lab2 k) (Lab2 k)
                    (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ)) *ᵥ
                  history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (t' : ℕ)) := by
    intro s hs
    simp only [slotsA, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [tableG_B_later_term hp W L hs ht'.1 ht'.2 θ]; ring
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, ← I_mul_Lstarθ_eq hp W θ]; ring

end Case4

/-! ### Cases 5–6 (`tableG_B_earlier`, `tableG_A_other`): vanishing `G`-insertions -/

section Cases56

variable {k D : ℕ}

/-- **C44, Case 5 (`tableG_B_earlier`)**: every `G`-insertion at `t' < s` vanishes (the test
`W.BG L s` is supported up to `s` and centered at `s` by `x_s`, for every `L : PIdx k`). -/
theorem tableG_B_earlier {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (L : PIdx k) {s t' : Fin P.L} (ht's : (t' : ℕ) < s) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
        dvGAt S p P L t' θ) = 0 := by
  unfold WeightData.vFirst dvGAt
  rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  have hZ : SuppLT (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
    (suppLT_zero_kron_one P _).mono (Nat.zero_le _)
  exact test_last P _ _ hA hB (hZ.suppLE.mul (suppLE_BG W L s))
    ((centeredTest_BG W L s θ).mul_left hZ) (fun _ _ => rfl)
    (fun j hj => insAt_of_ne P (fun h => by subst h; exact Nat.not_lt.mpr hj ht's) _)
    (insLocal_insAt P (keepsBlank_slotOp P (dVA_g S p L θ) (dVB_g S L θ) t')) _ _

/-- The `G`-derivative of box `A` at `τ = 0` vanishes on all non-ordinary labels. -/
theorem krausOf_dVA_g_of_not_ord (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k)
    {l : Lab2 k} (hl : l.isOrd = false) : TC.krausOf (dVA_g S p L θ) l = 0 := by
  have hk : TC.krausOf (dVA_g S p L θ) l =
      -(rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ) * branchA2 S p θ l := by
    ext x y
    rw [dVA_g, Matrix.neg_mul, Matrix.neg_mul]
    simp only [TC.krausOf_apply, Matrix.neg_apply]
    congr 1
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← TC.krausOf_apply (boxA2 S p 0 0 0 θ) l x' y, boxA2_tau_zero, TC.krausOf_stine]
  rw [hk]
  cases l with
  | ord f u v => simp [Lab2.isOrd] at hl
  | mark f u v =>
    rw [Matrix.neg_mul, neg_eq_zero, branchA2, Matrix.mul_smul, Matrix.mul_smul]
    have h0 : rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ *
        flipWire S .zero .bot f (gate2 θ.W) 1 v u = 0 := by
      simp only [rotGen, flipWire, Finset.sum_mul, Matrix.smul_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
      rw [TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ TC.Path.bot),
        TC.Sectors.coreOp_zero_left, smul_zero]
    rw [h0, smul_zero, smul_zero]
  | bot =>
    simp only [branchA2, rotGen, Matrix.neg_mul, neg_eq_zero, Finset.sum_mul, Matrix.smul_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ TC.Path.bot),
      TC.Sectors.coreOp_zero_left, smul_zero]
  | unused =>
    simp only [branchA2, rotGen, Matrix.neg_mul, neg_eq_zero, Finset.sum_mul, Matrix.smul_mul,
      TC.Sectors.coreOp_mul_unusedProj, smul_zero, Finset.sum_const_zero]

/-- Explicit formula for `(branchA2 S p θ (.ord f u v))ᴴ * TC.krausOf (dVA_g S p L θ)
(.ord f' u' v')`, used by Case 6 (`fairSignDeriv_boxA2_dVA_g`) and Case 7
(`slot_compress_G_calib`). -/
theorem branchA2_conjTranspose_mul_dVA_g_ord (S : TC.Sectors k D) (p : ℝ) (L : PIdx k)
    (θ : Theta2 k) (f f' : Fin 2) (u v u' v' : TC.Dat k) :
    (branchA2 S p θ (.ord f u v))ᴴ * TC.krausOf (dVA_g S p L θ) (.ord f' u' v') =
      ((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) * (pauli L)ᵀ v v') •
        ∑ h : Fin 2, (-(Complex.I * (flowSign (h + f') : ℂ))) •
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single (h + f + f') h 1)
            (Matrix.single u u' 1) := by
  have hkill_ret : rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ *
      flipWire S .one .zero f' (gate2 θ.U) 1 u' v' = 0 := by
    simp only [rotGen, flipWire, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => ?_
    rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.one TC.Path.one TC.Path.zero (by decide),
      TC.Sectors.coreOp_zero_left, smul_zero]
  have hkill_left : (flipWire S .one .zero f (gate2 θ.U) 1 u v)ᴴ *
      (rotGen S .one (fun h => (gate2 θ.G h)ᴴ) (pauli L)ᵀ *
        flipWire S .zero .one f' (fun h => (gate2 θ.G h)ᴴ) 1 v' u') = 0 := by
    have hL : (flipWire S .one .zero f (gate2 θ.U) 1 u v)ᴴ =
        ∑ h₁ : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single h₁ (h₁ + f) 1)
          (Matrix.single v u 1 * (gate2 θ.U (h₁ + f))ᴴ) := by
      simp only [flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
        Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Pi.one_apply,
        Matrix.mul_one]
    rw [hL, rotGen, flipWire, Finset.sum_mul]
    refine Finset.sum_eq_zero fun h₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h₃ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.one TC.Path.zero TC.Path.one (by decide),
      TC.Sectors.coreOp_zero_left, smul_zero]
  have hR : ∀ h : Fin 2, ((gate2 θ.G h)ᴴ)ᴴ * (gate2 θ.G h)ᴴ = 1 := fun h => by
    rw [Matrix.conjTranspose_conjTranspose]; exact gate2_mul_conjTranspose θ.G h
  rw [LCTableGAux.krausOf_dVA_g_eq, branchA2, branchA2, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.neg_mul,
    Matrix.mul_add, Matrix.mul_smul, hkill_ret, add_zero,
    Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hkill_left, smul_zero, add_zero,
    LCTableGAux.flipWire_adj_mul_rotGen_mul_flipWire S .zero .one f f'
      (fun h => (gate2 θ.G h)ᴴ) hR (pauli L)ᵀ v u v' u']
  simp only [smul_neg, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← neg_smul]
  congr 1
  have ha : amp2 k * star (amp2 k) = (2 * 2 ^ k : ℂ)⁻¹ := by
    rw [mul_comm]; exact LCTableGAux.star_amp2_mul_amp2_eq k
  have hs : (Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ) =
      ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; exact LCTableGAux.star_sqrt_mul_self_real (1 - p)
  calc -(amp2 k * (star (amp2 k) * (star (Real.sqrt (1 - p) : ℂ) *
          ((Real.sqrt (1 - p) : ℂ) * ((pauli L)ᵀ v v' *
            (Complex.I * (flowSign (h + f') : ℂ)))))))
      = -((amp2 k * star (amp2 k)) * ((Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ)) *
          (pauli L)ᵀ v v' * (Complex.I * (flowSign (h + f') : ℂ))) := by ring
    _ = ((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) * (pauli L)ᵀ v v') *
          -(Complex.I * (flowSign (h + f') : ℂ)) := by rw [ha, hs]; ring

/-- **Case 6 fair-sign derivative**: flipping `f ↦ f + 1` negates every diagonal Gram term
`(K_l)ᴴ K'_l` of `(boxA2 S p 0 0 0 θ, dVA_g S p L θ)` for every `L : PIdx k` (including `L = 0`,
FL-22). -/
theorem fairSignDeriv_boxA2_dVA_g (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) :
    FairSignDeriv (boxA2 S p 0 0 0 θ) (dVA_g S p L θ) := by
  refine ⟨flipLab2, fun l => ?_⟩
  cases l with
  | ord f u v =>
    rw [boxA2_tau_zero, TC.krausOf_stine]
    change (branchA2 S p θ (.ord (f + 1) u v))ᴴ * TC.krausOf (dVA_g S p L θ) (.ord (f + 1) u v) =
      -((branchA2 S p θ (.ord f u v))ᴴ * TC.krausOf (dVA_g S p L θ) (.ord f u v))
    rw [branchA2_conjTranspose_mul_dVA_g_ord, branchA2_conjTranspose_mul_dVA_g_ord,
      ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun h _ => ?_
    have hff : h + f + f = h := by fin_cases h <;> fin_cases f <;> decide
    have hff1 : h + (f + 1) + (f + 1) = h := by fin_cases h <;> fin_cases f <;> decide
    have hs : (flowSign (h + (f + 1)) : ℂ) = -(flowSign (h + f) : ℂ) := by
      fin_cases h <;> fin_cases f <;> simp
    rw [hff, hff1, hs, mul_neg, neg_neg, ← neg_smul, neg_neg]
  | mark f u v =>
    rw [krausOf_dVA_g_of_not_ord S p L θ (l := flipLab2 (.mark f u v)) rfl,
      krausOf_dVA_g_of_not_ord S p L θ (l := .mark f u v) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  | bot =>
    rw [krausOf_dVA_g_of_not_ord S p L θ (l := flipLab2 .bot) rfl,
      krausOf_dVA_g_of_not_ord S p L θ (l := .bot) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  | unused =>
    rw [krausOf_dVA_g_of_not_ord S p L θ (l := flipLab2 .unused) rfl,
      krausOf_dVA_g_of_not_ord S p L θ (l := .unused) rfl,
      Matrix.mul_zero, Matrix.mul_zero, neg_zero]

/-- At every `A`-slot `i`, the `G`-derivative slot insertion is centered (for every `L : PIdx k`,
including `L = 0`). -/
theorem centeredIns_dVA_g (S : TC.Sectors k D) (p : ℝ)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (L : PIdx k) {i : Fin P.L} (hi : P.pattern i = false) (θ : Theta2 k) :
    CenteredIns P (boxA2 S p 0 0 0 θ) (boxB2 S θ) i
      (slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) i) :=
  fairSign_deriv_centered P _ _ (dVA_g S p L θ) (dVB_g S L θ)
    ((fairSignDeriv_boxA2_dVA_g S p L θ).slotBox_of_false P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hi
      (dVB_g S L θ))

/-- **C44, Case 6 (`tableG_A_other`)**: every `G†`-insertion at an `A`-slot `i ≠ s` vanishes
(`i < s` by Case 5 / `x_s`, `s < i` by `insertion_last` / `x_i`, never using `Tr L = 0`). -/
theorem tableG_A_other {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (L : PIdx k) {s i : Fin P.L} (hi : P.pattern i = false) (his : i ≠ s) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
        dvGAt S p P L i θ) = 0 := by
  rcases lt_or_gt_of_ne his with hlt | hgt
  · exact tableG_B_earlier hp W L hlt θ
  · unfold WeightData.vFirst dvGAt
    rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
    have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
    have hB := boxB2_iso S θ
    have hX : SuppLT (i : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BG L s) :=
      ((suppLT_zero_kron_one P _).mono (Nat.zero_le _)).mul ((suppLE_BG W L s).mono hgt)
    exact insertion_last P _ _ hA hB (centeredIns_dVA_g S p P L hi θ) hX
      (fun _ _ => rfl) (insAt_self P i _) (fun j hj => insAt_of_ne P (Fin.ne_of_gt hj) _)
      (insLocal_insAt P (keepsBlank_slotOp P (dVA_g S p L θ) (dVB_g S L θ) i)) _ _

end Cases56

/-! ### Case 7 (`tableG_A_same`): same-slot `G†`-insertion at `A`-slot `s` -/

section Case7

variable {k D : ℕ}

/-- Coin average (C40(a)) + sample cancellation on slots `> s` for the coefficient inside `W.Tθ`. -/
theorem Tθ_coeff_eq_compress_lt {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (s : Fin P.L) :
    W.compressRefEnv (fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)) =
      W.compressRefEnvSet (slotsLT P.L s)
        (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r) := by
  have h1 : W.compressRefEnv (fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)) =
      W.compressRefEnv (fun r =>
        (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r * envToRefEnv (W.oEnv s r))) := by
    congr 1; funext r; congr 1
    have hcomm : Commute (envToRefEnv (W.oEnv s r)) (W.Jref s r) := by
      rw [oEnv_eq_diag W s r]; exact commute_ordKey_Jref W s s r _
    calc envToRefEnv (W.oEnv s r) * W.Jref s r
        = envToRefEnv (W.oEnv s r * W.oEnv s r) * W.Jref s r := by rw [oEnv_mul_self]
      _ = envToRefEnv (W.oEnv s r) * (envToRefEnv (W.oEnv s r) * W.Jref s r) := by
            rw [envToRefEnv_mul, Matrix.mul_assoc]
      _ = envToRefEnv (W.oEnv s r) * W.Jref s r * envToRefEnv (W.oEnv s r) := by
            rw [Matrix.mul_assoc, hcomm.eq]
  rw [h1, W.coin_average s (fun r => W.Jref s r)]
  have habsorb : ∀ r, envToRefEnv (wtOrdProjEnv s) * W.Jref s r * envToRefEnv (wtOrdProjEnv s) =
      envToRefEnv (wtOrdProjEnv s) * W.Jref s r := by
    intro r
    have hcomm : Commute (envToRefEnv (wtOrdProjEnv s)) (W.Jref s r) := by
      rw [wtOrdProjEnv_eq_diag s]; exact commute_ordKey_Jref W s s r _
    calc envToRefEnv (wtOrdProjEnv s) * W.Jref s r * envToRefEnv (wtOrdProjEnv s)
        = envToRefEnv (wtOrdProjEnv s) * (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) := by
            rw [Matrix.mul_assoc, ← hcomm.eq]
      _ = envToRefEnv (wtOrdProjEnv s * wtOrdProjEnv s) * W.Jref s r := by
            rw [← Matrix.mul_assoc, ← envToRefEnv_mul]
      _ = envToRefEnv (wtOrdProjEnv s) * W.Jref s r := by
            rw [wtOrdProjEnv, ← wtEnvReg_mul, wtOrdProjReg_mul_self]
  simp_rw [habsorb]
  refine W.compressRefEnvSet_eq_of_subset ?_ (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r)
    ?_ ?_
  · intro j hj
    simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hj, Finset.mem_univ j⟩
  · intro r r' hr _
    have hlt : ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) → r j = r' j := fun j hj =>
      hr j (by simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
    simp only [WeightData.Jref, W.c_past s r r' hlt, W.Cu_past s r r' hlt]
  · intro r j hjE hjnot M
    have hne : j ≠ s := (Finset.mem_erase.mp hjE).1
    have hge : (s : ℕ) ≤ (j : ℕ) := by
      simp only [slotsLT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
      exact hjnot
    have hle : (s : ℕ) + 1 ≤ (j : ℕ) :=
      lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
    exact commute_wtEnvReg_of_suppLT ((suppLE_wtOrdProjEnv s).mul (suppLE_Jref W s r)) hle M

set_option maxHeartbeats 1600000 in
/-- **Same-slot `G†`-compression and `v`-calibration at `A`-slot `s`**: summing over all
`L : PIdx k` collapses `-N⁻¹ x_s J_s(R) D_s(L)` against `∂_{G, L} S_s` to `i` times the
ordinary-branch `Π_0 Z_h` compression of `W.Tθ` (via `pauli_twirl` and `W.trace_Rs`). -/
theorem slot_compress_G_calib {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {s : Fin P.L} (hs : P.pattern s = false) (r : Fin P.L → W.Sm) (θ : Theta2 k) :
    (-(4 ^ k : ℂ)⁻¹) • ∑ L : PIdx k,
      (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
          envToRefEnv (W.Ds s r (pauli L))) *
        slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s =
      Complex.I •
        ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
          liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
          (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
            liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) := by
  ext ω₁ ω₂
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hRHS_assoc :
      (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
        (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
          liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)) =
      (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
        slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh) :=
    (Matrix.mul_assoc _ _ _).symm
  rw [hRHS_assoc]
  have hRHS_entry :
      (((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
        slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)) :
        CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k))) ω₁ ω₂ =
      if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.2 s = none ∧ ω₂.2.2 s = none then
        ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
          ((envToRefEnv (wtOrdProjEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
            (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l₁)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l₂))) *
            (((TC.krausOf (boxA2 S p 0 0 0 θ) l₁)ᴴ *
              (TC.krausOf (boxA2 S p 0 0 0 θ) l₂ * (S.pathProj .zero * S.Zh))) :
              CMatrix (Fin D)) ω₁.1.1 ω₂.1.1
      else 0 := by
    rcases ω₁ with ⟨⟨x₁, m₁⟩, r₁, κ₁⟩
    rcases ω₂ with ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
    have hunp : ∀ (f : Fin D × P.Mem → Ref k × Env2 P.L k → ℂ),
        ∑ a : Fin D × P.Mem, ∑ b : Ref k × Env2 P.L k, f a b =
        ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r' : Ref k, ∑ κ' : Env2 P.L k, f (x', m') (r', κ') := fun f => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun m' _ => Fintype.sum_prod_type _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hlhs : ∀ x' m' r' κ',
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)
          ((x', m'), r', κ') ((x₂, m₂), r₂, κ₂) =
        if m' = m₂ ∧ r' = r₂ ∧ κ' = κ₂ then (S.pathProj .zero * S.Zh) x' x₂ else 0 := by
      intro x' m' r' κ'
      simp only [liftData, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : m' = m₂ ∧ r' = r₂ ∧ κ' = κ₂
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · by_cases hm : m' = m₂ <;> by_cases hr : r' = r₂ <;> by_cases hκ : κ' = κ₂ <;> simp_all
    rw [hunp]
    simp_rw [hlhs, mul_ite, mul_zero]
    have hsum :
        ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r' : Ref k, ∑ κ' : Env2 P.L k,
          (if m' = m₂ ∧ r' = r₂ ∧ κ' = κ₂ then
            (((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
              slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s) :
              CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k))) ((x₁, m₁), r₁, κ₁) ((x', m'), r', κ') *
              (S.pathProj .zero * S.Zh) x' x₂
          else 0) =
        ∑ x' : Fin D,
          (((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
            slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s) :
            CMatrix (Omega P (Ref k) (Lab2 k) (Lab2 k))) ((x₁, m₁), r₁, κ₁) ((x', m₂), r₂, κ₂) *
            (S.pathProj .zero * S.Zh) x' x₂ := by
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single m₂]
      · rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single κ₂]
          · simp
          · intro κ' _ hκ'; simp [hκ']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r' _ hr'; simp [hr']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m' _ hm'; simp [hm']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine hsum.trans ?_
    simp_rw [LCTableGAux.slotOp_adj_mul_liftRun_mul_slotOp_false P _ _ _ _ hs]
    by_cases hcond : m₁ = m₂ ∧ κ₁ s = none ∧ κ₂ s = none
    · simp_rw [if_pos hcond]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply]
    · simp [hcond]
  rw [hRHS_entry]
  simp_rw [LCTableGAux.slotOp_adj_mul_liftRun_mul_slotOp_false P _ _ _ _ hs]
  rcases ω₁ with ⟨⟨x₁, m₁⟩, r₁, κ₁⟩
  rcases ω₂ with ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  dsimp only
  by_cases hcond : m₁ = m₂ ∧ κ₁ s = none ∧ κ₂ s = none
  · simp_rw [if_pos hcond]
    set J0 : TC.Dat k → TC.Dat k → ℂ := fun u u' =>
      W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl (.ord 0 u 0))))
        (r₂, Function.update κ₂ s (some (Sum.inl (.ord 0 u' 0))))
    have hcoeff_L : ∀ (L : PIdx k) (l₁ l₂ : Lab2 k),
        ((envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))) :
          CMatrix (RefEnv2 P.L k))
          (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
          (r₂, Function.update κ₂ s (some (Sum.inl l₂))) =
        match l₁, l₂ with
        | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ =>
          if f₁ = f₂ then
            (flowSign f₁ : ℂ) * J0 u₁ u₂ * (W.Rs s r * pauli L * W.Rs s r) v₁ v₂
          else 0
        | _, _ => 0 := by
      intro L l₁ l₂
      have hmid1 : ∀ l' : Lab2 k,
          ((envToRefEnv (wtOrdSignEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
            (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
            (r₂, Function.update κ₂ s (some (Sum.inl l'))) =
          (match l₁ with | .ord f _ _ => (flowSign f : ℂ) | _ => 0) *
            W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
              (r₂, Function.update κ₂ s (some (Sum.inl l'))) := by
        intro l'
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
            wtOrdSignEnv_eq_diag s, wtEnvReg_diagonal_apply, Function.comp_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Function.update_self, ordSignKey]
          cases l₁ <;> simp [wtOrdPart]
        · intro r' _ hr'; simp [envToRefEnv, Matrix.one_apply_ne (Ne.symm hr')]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · have hDs_zero : ∀ κ' : Env2 P.L k,
            Function.update κ' s none ≠ Function.update κ₂ s none →
            W.Ds s r (pauli L) κ' (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
          intro κ' hne
          rw [WeightData.Ds, LCTableGAux.wtEnvRegs_op1_slotOut, TC.Lens.op_apply]
          cases hlk : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).link
              κ' (Function.update κ₂ s (some (Sum.inl l₂))) with
          | none => rfl
          | some vw =>
            exfalso; apply hne
            have hs' := (TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful s)).mp hlk
            funext j
            by_cases hj : j = s
            · subst hj; simp
            · have := congrFun hs'.2 j
              simpa [LCTableGAux.slotOutLens_set_eq, Function.update_of_ne hj] using this
        have hsum_opt := LCTableGAux.sum_env_eq_sum_option s κ₂
          (fun κ' => ((envToRefEnv (wtOrdSignEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
              (r₁, Function.update κ₁ s (some (Sum.inl l₁))) (r₂, κ') *
            (envToRefEnv (W.Ds s r (pauli L))) (r₂, κ')
              (r₂, Function.update κ₂ s (some (Sum.inl l₂))))
          (fun κ' hne => by
            simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
            rw [hDs_zero κ' (by simpa [hcond.2.2] using hne), mul_zero])
        rw [hsum_opt, Fintype.sum_option]
        have hnone : W.Ds s r (pauli L) (Function.update κ₂ s none)
            (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
          rw [WeightData.Ds, LCTableGAux.wtEnvRegs_op1_slotOut, TC.Lens.op_apply,
            TC.Lens.link_of_get_left_eq_none (by simp [TC.slotOutLens_get])]; rfl
        have hinr : ∀ l' : Lab2 k, W.Ds s r (pauli L)
            (Function.update κ₂ s (some (Sum.inr l')))
            (Function.update κ₂ s (some (Sum.inl l₂))) = 0 := by
          intro l'
          rw [WeightData.Ds, LCTableGAux.wtEnvRegs_op1_slotOut, TC.Lens.op_apply]
          cases hlk : (TC.slotOutLens (Lab := Lab2 k ⊕ Lab2 k) (k := k) s).link
              (Function.update κ₂ s (some (Sum.inr l')))
              (Function.update κ₂ s (some (Sum.inl l₂))) with
          | none => rfl
          | some vw =>
            exfalso
            have hs' := (TC.Lens.link_eq_some_iff (TC.slotOutLens_lawful s)).mp hlk
            have hupd := congrFun hs'.2 s
            simp [LCTableGAux.slotOutLens_set_eq, TC.HasData.outField, TC.Lens.sum] at hupd
        simp only [show ∀ κ', envToRefEnv (W.Ds s r (pauli L)) (r₂, κ')
            (r₂, Function.update κ₂ s (some (Sum.inl l₂))) =
            W.Ds s r (pauli L) κ' (Function.update κ₂ s (some (Sum.inl l₂))) from fun _ => by
              simp [envToRefEnv, Matrix.kroneckerMap_apply],
          hnone, mul_zero, zero_add, Fintype.sum_sum_type, hinr, Finset.sum_const_zero, add_zero]
        cases l₁ with
        | ord f₁ u₁ v₁ =>
          cases l₂ with
          | ord f₂ u₂ v₂ =>
            rw [LCTableGAux.sum_lab2_ord _ (fun l' hl' => by
              rw [hmid1 l', LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl hl',
                mul_zero, zero_mul])]
            rw [Finset.sum_eq_single f₂]
            · rw [Finset.sum_eq_single u₂]
              · rw [Finset.sum_eq_single v₁]
                · rw [hmid1 (.ord f₂ u₂ v₁), LCTableGAux.Jref_ord_eval, WeightData.Ds,
                    LCTableGAux.op1_slotOut_ord_apply]
                  by_cases hff : f₁ = f₂ <;> simp [hff, J0]
                · intro v' _ hv'
                  rw [hmid1 (.ord f₂ u₂ v'), LCTableGAux.Jref_ord_eval, if_neg (by tauto),
                    mul_zero, zero_mul]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro u' _ hu'
                exact Finset.sum_eq_zero fun v' _ => by
                  rw [WeightData.Ds, LCTableGAux.op1_slotOut_ord_apply, if_neg (by tauto), mul_zero]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro f' _ hf'
              exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
                rw [WeightData.Ds, LCTableGAux.op1_slotOut_ord_apply, if_neg (by tauto), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          | mark _ _ _ =>
            refine Finset.sum_eq_zero fun l' _ => ?_
            cases hl' : l'.isOrd
            · rw [hmid1 l', LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl hl',
                mul_zero, zero_mul]
            · rw [WeightData.Ds, LCTableGAux.op1_slotOut_inl_eq_zero_of_ord_ne s _ _ _ _ _ hl' rfl,
                mul_zero]
          | bot =>
            refine Finset.sum_eq_zero fun l' _ => ?_
            cases hl' : l'.isOrd
            · rw [hmid1 l', LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl hl',
                mul_zero, zero_mul]
            · rw [WeightData.Ds, LCTableGAux.op1_slotOut_inl_eq_zero_of_ord_ne s _ _ _ _ _ hl' rfl,
                mul_zero]
          | unused =>
            refine Finset.sum_eq_zero fun l' _ => ?_
            cases hl' : l'.isOrd
            · rw [hmid1 l', LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl hl',
                mul_zero, zero_mul]
            · rw [WeightData.Ds, LCTableGAux.op1_slotOut_inl_eq_zero_of_ord_ne s _ _ _ _ _ hl' rfl,
                mul_zero]
        | mark _ _ _ =>
          refine Finset.sum_eq_zero fun l' _ => by rw [hmid1 l']; simp
        | bot =>
          refine Finset.sum_eq_zero fun l' _ => by rw [hmid1 l']; simp
        | unused =>
          refine Finset.sum_eq_zero fun l' _ => by rw [hmid1 l']; simp
      · intro r' _ hr'; simp [envToRefEnv, Matrix.one_apply_ne hr']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcoeff_R : ∀ (l₁ l₂ : Lab2 k),
        ((envToRefEnv (wtOrdProjEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
          (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
          (r₂, Function.update κ₂ s (some (Sum.inl l₂))) =
        match l₁, l₂ with
        | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ => if f₁ = f₂ ∧ v₁ = v₂ then J0 u₁ u₂ else 0
        | _, _ => 0 := by
      intro l₁ l₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtOrdProjEnv_eq_diag s, wtEnvReg_diagonal_apply, Function.comp_apply,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Function.update_self, ordSignKey]
        cases l₁ with
        | ord f₁ u₁ v₁ =>
          cases l₂ with
          | ord f₂ u₂ v₂ =>
            simp only [wtOrdPart]
            exact LCTableGAux.Jref_ord_eval W s r r₁ r₂ κ₁ κ₂ f₁ f₂ u₁ u₂ v₁ v₂
          | mark _ _ _ =>
            simp only [wtOrdPart]
            exact LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl rfl
          | bot =>
            simp only [wtOrdPart]
            exact LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl rfl
          | unused =>
            simp only [wtOrdPart]
            exact LCTableGAux.Jref_ord_nonord_left W s r r₁ r₂ κ₁ κ₂ _ _ rfl rfl
        | mark _ _ _ => simp [wtOrdPart]
        | bot => simp [wtOrdPart]
        | unused => simp [wtOrdPart]
      · intro r' _ hr'; simp [envToRefEnv, Matrix.one_apply_ne (Ne.symm hr')]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hL_eval :
        ∑ L : PIdx k, ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
          ((envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))) :
            CMatrix (RefEnv2 P.L k))
            (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
            (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
            (((TC.krausOf (boxA2 S p 0 0 0 θ) l₁)ᴴ * TC.krausOf (dVA_g S p L θ) l₂) :
              CMatrix (Fin D)) x₁ x₂ =
        -((4 ^ k : ℂ) * Complex.I * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
          ∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k, J0 u₁ u₂ *
            ∑ h : Fin 2, (flowSign h : ℂ) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u₁ u₂ 1) x₁ x₂) := by
      have hrewrite : ∀ L : PIdx k,
          ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
            ((envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))) :
              CMatrix (RefEnv2 P.L k))
              (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
              (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
              (((TC.krausOf (boxA2 S p 0 0 0 θ) l₁)ᴴ * TC.krausOf (dVA_g S p L θ) l₂) :
                CMatrix (Fin D)) x₁ x₂ =
          ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k, ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
            ((flowSign f : ℂ) * J0 u₁ u₂ * (W.Rs s r * pauli L * W.Rs s r) v₁ v₂) *
              (((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) * (pauli L)ᵀ v₁ v₂) *
                ∑ h : Fin 2, (-(Complex.I * (flowSign (h + f) : ℂ))) *
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u₁ u₂ 1) x₁ x₂) := by
        intro L
        rw [LCTableGAux.sum_lab2_ord _ (fun l₁ hl₁ => Finset.sum_eq_zero fun l₂ _ => by
          rw [hcoeff_L]; cases l₁ <;> simp [Lab2.isOrd] at hl₁ ⊢)]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u₁ _ =>
          Finset.sum_congr rfl fun v₁ _ => ?_
        rw [LCTableGAux.sum_lab2_ord _ (fun l₂ hl₂ => by
          rw [hcoeff_L]; cases l₂ <;> simp [Lab2.isOrd] at hl₂ ⊢)]
        rw [Finset.sum_eq_single f]
        · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          rw [hcoeff_L]; dsimp only
          rw [if_pos rfl, boxA2_tau_zero, TC.krausOf_stine,
            branchA2_conjTranspose_mul_dVA_g_ord]
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
            show ∀ h : Fin 2, h + f + f = h from fun h => by fin_cases h <;> fin_cases f <;> decide]
        · intro f₂ _ hf₂
          exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
            rw [hcoeff_L]; dsimp only; rw [if_neg (Ne.symm hf₂), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hrewrite]
      have hpauli :
          ∑ L : PIdx k, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            (W.Rs s r * pauli L * W.Rs s r) v₁ v₂ * (pauli L)ᵀ v₁ v₂ =
          (4 ^ k : ℂ) * (2 ^ k : ℂ) := by
        have htr : ∀ L : PIdx k,
            ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
              (W.Rs s r * pauli L * W.Rs s r) v₁ v₂ * (pauli L)ᵀ v₁ v₂ =
            (W.Rs s r * pauli L * W.Rs s r * pauli L).trace := fun L => by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [htr]
        have hpt := pauli_twirl_trace (W.Rs s r) (W.Rs s r)
        rw [W.trace_Rs s r] at hpt
        have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        rw [mul_div_cancel_right₀ _ h2ne] at hpt
        calc ∑ L : PIdx k, (W.Rs s r * pauli L * W.Rs s r * pauli L).trace
            = (4 ^ k : ℂ) * ((4 ^ k : ℂ)⁻¹ *
                ∑ L : PIdx k, (W.Rs s r * pauli L * W.Rs s r * pauli L).trace) := by
              rw [← mul_assoc, mul_inv_cancel₀ h4ne, one_mul]
          _ = (4 ^ k : ℂ) * (2 ^ k : ℂ) := by rw [hpt]
      have hswap :
          ∑ L : PIdx k, ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
            ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
              ((flowSign f : ℂ) * J0 u₁ u₂ * (W.Rs s r * pauli L * W.Rs s r) v₁ v₂) *
                (((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) * (pauli L)ᵀ v₁ v₂) *
                  ∑ h : Fin 2, (-(Complex.I * (flowSign (h + f) : ℂ))) *
                    S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (Matrix.single u₁ u₂ 1) x₁ x₂) =
          (∑ L : PIdx k, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
              (W.Rs s r * pauli L * W.Rs s r) v₁ v₂ * (pauli L)ᵀ v₁ v₂) *
            ((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
              ∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k, J0 u₁ u₂ *
                ∑ f : Fin 2, ∑ h : Fin 2,
                  (-((flowSign f : ℂ) * (Complex.I * (flowSign (h + f) : ℂ)))) *
                    S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (Matrix.single u₁ u₂ 1) x₁ x₂) := by
        let A : PIdx k → TC.Dat k → TC.Dat k → ℂ := fun L v₁ v₂ =>
          (W.Rs s r * pauli L * W.Rs s r) v₁ v₂ * (pauli L)ᵀ v₁ v₂
        let B : Fin 2 → TC.Dat k → TC.Dat k → ℂ := fun f u₁ u₂ =>
          (2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
            J0 u₁ u₂ * ∑ h : Fin 2,
              (-((flowSign f : ℂ) * (Complex.I * (flowSign (h + f) : ℂ)))) *
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                  (Matrix.single u₁ u₂ 1) x₁ x₂
        have hfac : ∀ L f u₁ v₁ u₂ v₂,
            ((flowSign f : ℂ) * J0 u₁ u₂ * (W.Rs s r * pauli L * W.Rs s r) v₁ v₂) *
              (((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) * (pauli L)ᵀ v₁ v₂) *
                ∑ h : Fin 2, (-(Complex.I * (flowSign (h + f) : ℂ))) *
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u₁ u₂ 1) x₁ x₂) =
            A L v₁ v₂ * B f u₁ u₂ := by
          intro L f u₁ v₁ u₂ v₂
          simp only [A, B, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        simp_rw [hfac]
        calc ∑ L, ∑ f, ∑ u₁, ∑ v₁, ∑ u₂, ∑ v₂, A L v₁ v₂ * B f u₁ u₂
            = ∑ L, ∑ v₁, ∑ v₂, ∑ f, ∑ u₁, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ := by
                refine Finset.sum_congr rfl fun L _ => ?_
                calc ∑ f, ∑ u₁, ∑ v₁, ∑ u₂, ∑ v₂, A L v₁ v₂ * B f u₁ u₂
                    = ∑ f, ∑ u₁, ∑ v₁, ∑ v₂, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ :=
                        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u₁ _ =>
                          Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
                  _ = ∑ f, ∑ v₁, ∑ u₁, ∑ v₂, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ :=
                        Finset.sum_congr rfl fun f _ => Finset.sum_comm
                  _ = ∑ f, ∑ v₁, ∑ v₂, ∑ u₁, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ :=
                        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v₁ _ =>
                          Finset.sum_comm
                  _ = ∑ v₁, ∑ f, ∑ v₂, ∑ u₁, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ := Finset.sum_comm
                  _ = ∑ v₁, ∑ v₂, ∑ f, ∑ u₁, ∑ u₂, A L v₁ v₂ * B f u₁ u₂ :=
                        Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
          _ = (∑ L, ∑ v₁, ∑ v₂, A L v₁ v₂) * (∑ f, ∑ u₁, ∑ u₂, B f u₁ u₂) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by
                congr 1
                rw [Finset.sum_comm]
                simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                  (f := fun f u₂ => B f _ u₂)]
                simp only [B, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
                refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun h _ => by ring
      rw [hswap, hpauli]
      have hsign : ∀ h : Fin 2,
          ∑ f : Fin 2, -((flowSign f : ℂ) * (Complex.I * (flowSign (h + f) : ℂ))) =
          -(2 * Complex.I * (flowSign h : ℂ)) := fun h => by
        fin_cases h <;> simp [Fin.sum_univ_two, flowSign] <;> ring
      have hfh : ∀ u₁ u₂ : TC.Dat k,
          ∑ f : Fin 2, ∑ h : Fin 2,
            (-((flowSign f : ℂ) * (Complex.I * (flowSign (h + f) : ℂ)))) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u₁ u₂ 1) x₁ x₂ =
          -(2 * Complex.I) * ∑ h : Fin 2, (flowSign h : ℂ) *
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              (Matrix.single u₁ u₂ 1) x₁ x₂ := fun u₁ u₂ => by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.sum_mul, hsign h]; ring
      simp_rw [hfh, ← mul_assoc, mul_comm (J0 _ _) (-(2 * Complex.I)), mul_assoc, ← Finset.mul_sum]
      have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp [h2ne]
    have hR_eval :
        ∑ l₁ : Lab2 k, ∑ l₂ : Lab2 k,
          ((envToRefEnv (wtOrdProjEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
            (r₁, Function.update κ₁ s (some (Sum.inl l₁)))
            (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
            (((TC.krausOf (boxA2 S p 0 0 0 θ) l₁)ᴴ *
              (TC.krausOf (boxA2 S p 0 0 0 θ) l₂ * (S.pathProj .zero * S.Zh))) :
              CMatrix (Fin D)) x₁ x₂ =
        ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
          ∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k, J0 u₁ u₂ *
            ∑ h : Fin 2, (flowSign h : ℂ) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u₁ u₂ 1) x₁ x₂ := by
      have hgram : ∀ (f : Fin 2) (u₁ u₂ v : TC.Dat k),
          (branchA2 S p θ (.ord f u₁ v))ᴴ *
            (branchA2 S p θ (.ord f u₂ v) * (S.pathProj .zero * S.Zh)) =
          ((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ)) •
            ∑ h : Fin 2, (flowSign h : ℂ) •
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u₁ u₂ 1) := by
        intro f u₁ u₂ v
        have hret_R : flipWire S .one .zero f (gate2 θ.U) 1 u₂ v * (S.pathProj .zero * S.Zh) = 0 := by
          rw [← Matrix.mul_assoc]
          have h0 : flipWire S .one .zero f (gate2 θ.U) 1 u₂ v * S.pathProj .zero = 0 := by
            simp only [flipWire, TC.Sectors.pathProj, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h _ => ?_
            rw [TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.zero TC.Path.one TC.Path.zero (by decide),
              TC.Sectors.coreOp_zero_left]
          rw [h0, Matrix.zero_mul]
        have hret_L : (flipWire S .one .zero f (gate2 θ.U) 1 u₁ v)ᴴ *
            (flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u₂ *
              (S.pathProj .zero * S.Zh)) = 0 := by
          have hL : (flipWire S .one .zero f (gate2 θ.U) 1 u₁ v)ᴴ =
              ∑ h₁ : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single h₁ (h₁ + f) 1)
                (Matrix.single v u₁ 1 * (gate2 θ.U (h₁ + f))ᴴ) := by
            simp only [flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
              Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Pi.one_apply,
              Matrix.mul_one]
          rw [hL, flipWire, Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
          rw [← Matrix.mul_assoc, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne (1 : ℂ) TC.Path.one TC.Path.zero TC.Path.one (by decide),
            TC.Sectors.coreOp_zero_left, Matrix.zero_mul]
        have hright : ((Real.sqrt (1 - p) : ℂ) •
            flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u₂ +
            flipWire S .one .zero f (gate2 θ.U) 1 u₂ v) * (S.pathProj .zero * S.Zh) =
            (Real.sqrt (1 - p) : ℂ) •
              (flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u₂ *
                (S.pathProj .zero * S.Zh)) := by
          rw [Matrix.add_mul, hret_R, add_zero, Matrix.smul_mul]
        rw [branchA2, branchA2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          hright, Matrix.mul_smul, Matrix.add_mul, hret_L, add_zero, Matrix.smul_mul,
          LCTableGAux.flipWire_adj_mul_flipWire_mul_pathZero_Zh S f (gate2 θ.G)
            (gate2_mul_conjTranspose θ.G) u₁ v u₂ v, if_pos rfl]
        simp only [smul_smul, ← mul_assoc, LCTableGAux.star_amp2_mul_amp2_eq]
        congr 1
        rw [mul_assoc, mul_comm (Real.sqrt (1 - p) : ℂ), LCTableGAux.star_sqrt_mul_self_real]
      rw [LCTableGAux.sum_lab2_ord _ (fun l₁ hl₁ => Finset.sum_eq_zero fun l₂ _ => by
        rw [hcoeff_R]; cases l₁ <;> simp [Lab2.isOrd] at hl₁ ⊢)]
      have hterm : ∀ (f : Fin 2) (u₁ v₁ : TC.Dat k),
          ∑ l₂ : Lab2 k,
            ((envToRefEnv (wtOrdProjEnv s) * W.Jref s r) : CMatrix (RefEnv2 P.L k))
              (r₁, Function.update κ₁ s (some (Sum.inl (.ord f u₁ v₁))))
              (r₂, Function.update κ₂ s (some (Sum.inl l₂))) *
              (((TC.krausOf (boxA2 S p 0 0 0 θ) (.ord f u₁ v₁))ᴴ *
                (TC.krausOf (boxA2 S p 0 0 0 θ) l₂ * (S.pathProj .zero * S.Zh))) :
                CMatrix (Fin D)) x₁ x₂ =
          ∑ u₂ : TC.Dat k, J0 u₁ u₂ *
            (((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ)) *
              ∑ h : Fin 2, (flowSign h : ℂ) *
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                  (Matrix.single u₁ u₂ 1) x₁ x₂) := by
        intro f u₁ v₁
        rw [LCTableGAux.sum_lab2_ord _ (fun l₂ hl₂ => by
          rw [hcoeff_R]; cases l₂ <;> simp [Lab2.isOrd] at hl₂ ⊢)]
        rw [Finset.sum_eq_single f]
        · refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_eq_single v₁]
          · rw [hcoeff_R]; dsimp only
            rw [if_pos ⟨rfl, rfl⟩, boxA2_tau_zero, TC.krausOf_stine, hgram]
            simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          · intro v₂ _ hv₂; rw [hcoeff_R]; dsimp only; rw [if_neg (by tauto), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro f₂ _ hf₂
          exact Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
            rw [hcoeff_R]; dsimp only; rw [if_neg (by tauto), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      calc (2 : ℂ) * ∑ u₁ : TC.Dat k, (2 : ℂ) ^ k * ∑ u₂ : TC.Dat k,
              J0 u₁ u₂ * (((2 * 2 ^ k : ℂ)⁻¹ * ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ)) *
                ∑ h : Fin 2, (flowSign h : ℂ) *
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u₁ u₂ 1) x₁ x₂)
          = ∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k,
              ((2 * (2 : ℂ) ^ k) * (2 * (2 : ℂ) ^ k)⁻¹) *
                (((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
                  (J0 u₁ u₂ * ∑ h : Fin 2, (flowSign h : ℂ) *
                    S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (Matrix.single u₁ u₂ 1) x₁ x₂)) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by ring
        _ = ((Real.sqrt (1 - p) ^ 2 : ℝ) : ℂ) *
              ∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k,
                J0 u₁ u₂ * ∑ h : Fin 2, (flowSign h : ℂ) *
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u₁ u₂ 1) x₁ x₂ := by
            rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero h2ne)]
            simp only [one_mul, Finset.mul_sum]
    rw [hL_eval, hR_eval]
    have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h4ne]
  · simp [hcond]

set_option maxHeartbeats 800000 in
/-- **C44, Case 7 (`tableG_A_same`)**: summing the same-slot `G†`-insertion terms (`i = s`) over
all `L : PIdx k` and `s ∈ slotsA P` yields `i κ T(θ)` with `κ = 1 - 1 / 4^k`. -/
theorem tableG_A_same {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    ∑ L : PIdx k, ∑ s ∈ slotsA P,
      star (W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
          dvGAt S p P L s θ) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Tθ θ := by
  have hA := boxA2_iso S (τ := 0) hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB := boxB2_iso S θ
  rw [Finset.sum_comm, WeightData.Tθ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hspat : P.pattern s = false := (Finset.mem_filter.mp hs).2
  rw [Tθ_coeff_eq_compress_lt W s]
  let F : Finset (Fin P.L → W.Sm) :=
    Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ j ∉ slotsLT P.L s, r j = W.tails
  have hterm_s : ∀ L : PIdx k,
      star (W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ
          dvGAt S p P L s θ) =
      (1 - (4 ^ k : ℂ)⁻¹) * (-(4 ^ k : ℂ)⁻¹) *
        ∑ r ∈ F,
          star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (s : ℕ)) ⬝ᵥ
            ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
                (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
              ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
                liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
                  envToRefEnv (W.Ds s r (pauli L))) *
                slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s) *
              liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) *ᵥ
              history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (s : ℕ)) := by
    intro L
    rw [BG_eq_prefixSL W L hspat, prefixSL_eq_compress_lt W s L, lift_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show -((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹) = (1 - (4 ^ k : ℂ)⁻¹) * (-(4 ^ k : ℂ)⁻¹) by ring]
    congr 1
    rw [WeightData.compressRefEnvSet, LCBackwardAAux.lift_sum, Finset.mul_sum,
      Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold WeightData.vFirst dvGAt
    rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
    have hZ : SuppLT (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
      (suppLT_zero_kron_one P _).mono (Nat.zero_le _)
    have hS : SuppLT (s : ℕ) (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) :=
      suppLT_sampEnvSet W (fun j hj => (Finset.mem_filter.mp hj).2) r
    have hMid : SuppLE (s : ℕ) (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
        envToRefEnv (W.Ds s r (pauli L))) :=
      ((suppLE_wtOrdSignEnv s).mul (suppLE_Jref W s r)).mul (suppLE_Ds W s r (pauli L))
    have hX : SuppLE (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) *
        ((envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ *
          (envToRefEnv (wtOrdSignEnv s) * W.Jref s r * envToRefEnv (W.Ds s r (pauli L))) *
          envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) :=
      hZ.suppLE.mul ((hS.conjTranspose.suppLE.mul hMid).mul hS.suppLE)
    rw [cancel_backwards P _ _ hA hB hX (fun _ _ => rfl)
      (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)
      (insLocal_insAt P (keepsBlank_slotOp P (dVA_g S p L θ) (dVB_g S L θ) s)) _ _]
    rw [runHist_succ P _ _ _ _ s.isLt, runHist_succ P _ _ _ _ s.isLt,
      insOps_of_eq_none P _ _ rfl, insOps_of_eq_some P _ _ (insAt_self P s _),
      runHist_none, LCTableGAux.runHist_insAt_of_le P _ _ s _ _ le_rfl,
      LCTableGAux.inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
      LCTableGAux.inner_mulVec_conj]
    congr 1; congr 1
    rw [← Matrix.mul_assoc (refEnvZh' P k (Lab2 k) (Lab2 k)),
      ← Matrix.mul_assoc (refEnvZh' P k (Lab2 k) (Lab2 k)), liftRun_mul, liftRun_mul]
    calc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            (liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
              liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
                envToRefEnv (W.Ds s r (pauli L))) *
              liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) *
            slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s
        = ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ)) *
            liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
              envToRefEnv (W.Ds s r (pauli L))) *
            (liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) *
              slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s) := by
          simp only [Matrix.mul_assoc]
      _ = liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
                envToRefEnv (W.Ds s r (pauli L))) *
              slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s) *
            liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) := by
          rw [slotOp_conjTranspose_mul_liftRun P _ _ (hZ.mul hS.conjTranspose) le_rfl,
            liftRun_mul_slotOp P _ _ hS le_rfl]
          simp only [Matrix.mul_assoc]
  have hRHS_s :
      star (W.vFirst θ) ⬝ᵥ
        ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
          lift P (W.compressRefEnvSet (slotsLT P.L s)
            (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r))) *ᵥ
          W.chiVec s θ) =
      ∑ r ∈ F,
        star (history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (s : ℕ)) ⬝ᵥ
          ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
              (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
                liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) *
            liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) *ᵥ
            history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (s : ℕ)) := by
    rw [WeightData.compressRefEnvSet, LCBackwardAAux.lift_sum, Finset.mul_sum,
      Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold WeightData.vFirst WeightData.chiVec
    rw [← runWith_none, outRefOp_refZh'_eq_lift P, ← lift_mul]
    have hZ : SuppLT (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
      (suppLT_zero_kron_one P _).mono (Nat.zero_le _)
    have hS : SuppLT (s : ℕ) (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) :=
      suppLT_sampEnvSet W (fun j hj => (Finset.mem_filter.mp hj).2) r
    have hMid : SuppLE (s : ℕ) (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) :=
      (suppLE_wtOrdProjEnv s).mul (suppLE_Jref W s r)
    have hX : SuppLE (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) *
        ((envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ *
          (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
          envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) :=
      hZ.suppLE.mul ((hS.conjTranspose.suppLE.mul hMid).mul hS.suppLE)
    have hkeep : KeepsBlank P s
        (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
          liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)) :=
      LCTableGAux.keepsBlank_slotOp_mul_liftData P (boxA2 S p 0 0 0 θ) (boxB2 S θ) s _
    rw [cancel_backwards P _ _ hA hB hX (fun _ _ => rfl)
      (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)
      (insLocal_insAt P hkeep) _ _]
    rw [runHist_succ P _ _ _ _ s.isLt, runHist_succ P _ _ _ _ s.isLt,
      insOps_of_eq_none P _ _ rfl, insOps_of_eq_some P _ _ (insAt_self P s _),
      runHist_none, LCTableGAux.runHist_insAt_of_le P _ _ s _ _ le_rfl,
      LCTableGAux.inner_mulVec_conj, conjTranspose_midOp_mul_liftRun_mul_midOp,
      LCTableGAux.inner_mulVec_conj]
    congr 1; congr 1
    rw [← Matrix.mul_assoc (refEnvZh' P k (Lab2 k) (Lab2 k)),
      ← Matrix.mul_assoc (refEnvZh' P k (Lab2 k) (Lab2 k)), liftRun_mul, liftRun_mul]
    calc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            (liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
              liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
              liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) *
            (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
              liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))
        = ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ)) *
            liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
            ((liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) *
              slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s) *
              liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)) := by
          simp only [Matrix.mul_assoc]
      _ = liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
              (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
                liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) *
            liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) := by
          rw [slotOp_conjTranspose_mul_liftRun P _ _ (hZ.mul hS.conjTranspose) le_rfl,
            liftRun_mul_slotOp P _ _ hS le_rfl,
            Matrix.mul_assoc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s),
            ← liftData_mul_liftRun]
          simp only [Matrix.mul_assoc]
  simp_rw [hterm_s]
  rw [← Finset.mul_sum, Finset.sum_comm, hRHS_s,
    mul_assoc (1 - (4 ^ k : ℂ)⁻¹) (-(4 ^ k : ℂ)⁻¹),
    mul_comm Complex.I (1 - (4 ^ k : ℂ)⁻¹), mul_assoc (1 - (4 ^ k : ℂ)⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← smul_eq_mul (-(4 ^ k : ℂ)⁻¹), ← smul_eq_mul Complex.I, ← dotProduct_sum, ← Matrix.sum_mulVec,
    ← dotProduct_smul, ← Matrix.smul_mulVec, ← dotProduct_smul, ← Matrix.smul_mulVec]
  congr 1; congr 1
  calc (-(4 ^ k : ℂ)⁻¹) • ∑ L : PIdx k,
          liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
              (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
            ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
                envToRefEnv (W.Ds s r (pauli L))) *
              slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s) *
            liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))
      = liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
            (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
          ((-(4 ^ k : ℂ)⁻¹) • ∑ L : PIdx k,
            (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
              liftRun P (envToRefEnv (wtOrdSignEnv s) * W.Jref s r *
                envToRefEnv (W.Ds s r (pauli L))) *
              slotOp P (Ref k) (dVA_g S p L θ) (dVB_g S L θ) s) *
          liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = Complex.I • (liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k) *
            (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))ᴴ) *
          ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
            (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
              liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) *
          liftRun P (envToRefEnv (W.sampEnvSet (slotsLT P.L s) r))) := by
        rw [slot_compress_G_calib W hspat r θ, Matrix.mul_smul, Matrix.smul_mul]

end Case7

/-! ### Combined cancellation table (`table`) and Case 8 (`a_first_bound`, `[H32]`) -/

section TableAndBound

variable {k D : ℕ}

/-- **Total `G`-variation circuit term** (C44 cases 4–7 combined):
`⟨v_first(θ) | Z_{h'} 𝒟_G v_first(θ)⟩ = -i κ L_*(θ) + i κ T(θ)`. -/
theorem tableG_circuit {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DG θ) =
      -(Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Lstarθ θ) +
        Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Tθ θ := by
  rw [← tableG_B_later hp W θ, ← tableG_A_same hp W θ, ← Finset.sum_add_distrib]
  unfold WeightData.DG
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [WeightData.BGsum, LCBackwardAAux.lift_sum, Matrix.sum_mulVec, Matrix.mulVec_sum,
    dotProduct_sum, ← Finset.sum_add_distrib]
  have hsub :
      ∑ s : Fin P.L,
          star (W.vFirst θ) ⬝ᵥ
            (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ (lift P (W.BG L s) *ᵥ W.dvG L θ)) =
        ∑ s ∈ slotsA P,
          star (W.vFirst θ) ⬝ᵥ
            (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ (lift P (W.BG L s) *ᵥ W.dvG L θ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    simp only [slotsA, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have h0 : W.BG L s = 0 := by simp [WeightData.BG, hs]
    rw [h0, lift, Matrix.kronecker_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, dotProduct_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [slotsA, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [dvG_eq_sum W L θ, Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_sum]
  simp_rw [Matrix.mulVec_mulVec]
  set f : Fin P.L → ℂ := fun j =>
    star (W.vFirst θ) ⬝ᵥ
      ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) * lift P (W.BG L s)) *ᵥ dvGAt S p P L j θ)
  set Slt := Finset.univ.filter (fun t' : Fin P.L => P.pattern t' = true ∧ (s : ℕ) < t')
  have hs_not_mem : s ∉ Slt := by
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, hs, Bool.false_eq_true,
      false_and, not_false_eq_true]
  calc ∑ j : Fin P.L, f j
      = ∑ j ∈ insert s Slt, f j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Slt, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and] at hj
        cases hjpat : P.pattern j
        · exact tableG_A_other hp W L hjpat hj.1 θ
        · exact tableG_B_earlier hp W L
            (lt_of_le_of_ne (Nat.le_of_not_lt (hj.2 hjpat)) fun h => hj.1 (Fin.ext h)) θ
    _ = f s + ∑ j ∈ Slt, f j := Finset.sum_insert hs_not_mem
    _ = (∑ j ∈ Slt, f j) + f s := add_comm _ _

/-- **C44 (`table`, pointwise cancellation table)**: combining `LCTableV.tableV_circuit` (Cases
1–3) with `tableG_circuit` (Cases 4–7) cancels `± i κ L_*(θ)` and yields
`⟨v_first(θ) | Z_{h'} 𝒟_{V, G} v_first(θ)⟩ = i κ T(θ)` for every `θ : Theta2 k`. -/
theorem table {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DVG θ) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.Tθ θ := by
  rw [WeightData.DVG, Matrix.mulVec_add, dotProduct_add, tableV_circuit hp W θ,
    tableG_circuit hp W θ]
  ring

/-- Integrated circuit term of the `(V, G)`-variation:
`E ⟨v_first | Z_{h'} 𝒟_{V, G} v_first⟩ = i κ E T`. -/
theorem table_integral {S : TC.Sectors k D} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P) :
    ∫ θ, star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DVG θ)
        ∂(haar2 k) =
      Complex.I * (1 - (4 ^ k : ℂ)⁻¹) * W.ET := by
  have hfun : ∀ θ,
      star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DVG θ) =
        (Complex.I * (1 - (4 ^ k : ℂ)⁻¹)) * W.Tθ θ := fun θ => table hp W θ
  simp_rw [hfun]; exact MeasureTheory.integral_const_mul _ _

/-- **C44, Case 8 (`a_first_bound_norm`, LApp `[H32]`)**: for `p ∈ [0, 1]` and `P.ErrLE ε`,
`|W.aFirst - (1 - 1 / 4^k) * Re E T| ≤ 2 √ε · W.normFirst`. -/
theorem a_first_bound_norm [NeZero D] {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {ε : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * Real.sqrt ε * W.normFirst := by
  have hminus : ∀ θ,
      ∑ ω, ‖((tableResponseSetting W).Pminus *ᵥ (tableResponseSetting W).w θ) ω‖ ^ 2 ≤ ε :=
    fun θ => minus_part_le S hP false
      (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ) (boxB2_iso S θ)
      (wtCorr S false θ) (tableCorr_mem_unitaryGroup S θ) (tableCorr_ideal_parity S hp θ)
  have hresp := (tableResponseSetting W).response_bound hminus
  have hμ : (tableResponseSetting W).μ = haar2 k := rfl
  have hDv : (tableResponseSetting W).Dv = W.DVG := funext (tableResponseSetting_Dv W)
  have hZh' : (tableResponseSetting W).Zh' = outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) := rfl
  have hSig : (tableResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) :=
    tableResponseSetting_Sig W
  have hM : ∀ θ, (tableResponseSetting W).Mtest θ = W.Mfirst := tableResponseSetting_Mtest W
  simp only [hμ, hDv, hZh', tableResponseSetting_v, tableResponseSetting_w, hSig, hM] at hresp
  rw [table_integral hp W, table_output_integral W] at hresp
  have hκ : (1 - (4 ^ k : ℂ)⁻¹) = ((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [hκ, show Complex.I * ((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - Complex.I * (W.aFirst : ℂ) =
      Complex.I * (((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)) by ring,
    norm_mul, Complex.norm_I, one_mul, add_comm (L2 (haar2 k) W.DVG)] at hresp
  have hre : ((((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)).re) =
      (1 - 1 / (4 : ℝ) ^ k) * W.ET.re - W.aFirst := by
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]
  calc |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re|
      = |(1 - 1 / (4 : ℝ) ^ k) * W.ET.re - W.aFirst| := abs_sub_comm _ _
    _ = |(((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)).re| := by rw [hre]
    _ ≤ ‖((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * Real.sqrt ε * W.normFirst := hresp

/-- **C44, Case 8 (`a_first_bound`, plan's name, LApp `[H32]`)**: if `W.normFirst ≤ B`, then
`|W.aFirst - (1 - 1 / 4^k) * Re E T| ≤ 2 B √ε` (covers both the two-list scale `B = C · b √β`
and the equal-budget scale `B = C · b^{3/2}`, and feeds directly into
`LCOrders.eq_rotation_of_a_first` in `TCRegimeHigh`). -/
theorem a_first_bound [NeZero D] {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {ε B : ℝ} (hP : P.ErrLE ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hF : W.normFirst ≤ B) :
    |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * B * Real.sqrt ε := by
  calc |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re|
      ≤ 2 * Real.sqrt ε * W.normFirst := a_first_bound_norm W hP hp
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = 2 * B * Real.sqrt ε := by ring

/-- **C44, Case 8 (two-list form, LApp `[H32]`)**: for `HP : TC.HighParams cs k` and
`W : WeightData S HP.p P`, if `W.normFirst ≤ C * (HP.b * √HP.β)`, then
`|W.aFirst - HP.κ * Re E T| ≤ 2 C (HP.b √HP.β) √ε`. -/
theorem a_first_bound_twoList [NeZero D] {S : TC.Sectors k D} {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : P.ErrLE ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aFirst - HP.κ * W.ET.re| ≤ 2 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [TC.HighParams.κ, mul_assoc] using a_first_bound W hP (highP_mem_Icc HP) hF

/-- **C44, Case 8 (`a_first_bound_norm_of_error`, LApp `[H32]`, family-local)**: for `p ∈ [0, 1]`
and `TC.ErrLEOnFam2Zero P S p ε`, `|W.aFirst - (1 - 1 / 4^k) * Re E T| ≤ 2 √ε · W.normFirst`. -/
theorem a_first_bound_norm_of_error [NeZero D] {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * Real.sqrt ε * W.normFirst := by
  have hminus : ∀ θ,
      ∑ ω, ‖((tableResponseSetting W).Pminus *ᵥ (tableResponseSetting W).w θ) ω‖ ^ 2 ≤ ε :=
    fun θ => minus_part_le_of_error S false
      (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ) (boxB2_iso S θ)
      (hP hp θ)
      (wtCorr S false θ) (tableCorr_mem_unitaryGroup S θ) (tableCorr_ideal_parity S hp θ)
  have hresp := (tableResponseSetting W).response_bound hminus
  have hμ : (tableResponseSetting W).μ = haar2 k := rfl
  have hDv : (tableResponseSetting W).Dv = W.DVG := funext (tableResponseSetting_Dv W)
  have hZh' : (tableResponseSetting W).Zh' = outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) := rfl
  have hSig : (tableResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) :=
    tableResponseSetting_Sig W
  have hM : ∀ θ, (tableResponseSetting W).Mtest θ = W.Mfirst := tableResponseSetting_Mtest W
  simp only [hμ, hDv, hZh', tableResponseSetting_v, tableResponseSetting_w, hSig, hM] at hresp
  rw [table_integral hp W, table_output_integral W] at hresp
  have hκ : (1 - (4 ^ k : ℂ)⁻¹) = ((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [hκ, show Complex.I * ((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - Complex.I * (W.aFirst : ℂ) =
      Complex.I * (((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)) by ring,
    norm_mul, Complex.norm_I, one_mul, add_comm (L2 (haar2 k) W.DVG)] at hresp
  have hre : ((((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)).re) =
      (1 - 1 / (4 : ℝ) ^ k) * W.ET.re - W.aFirst := by
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]
  calc |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re|
      = |(1 - 1 / (4 : ℝ) ^ k) * W.ET.re - W.aFirst| := abs_sub_comm _ _
    _ = |(((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)).re| := by rw [hre]
    _ ≤ ‖((1 - 1 / (4 : ℝ) ^ k : ℝ) : ℂ) * W.ET - (W.aFirst : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * Real.sqrt ε * W.normFirst := hresp

/-- **C44, Case 8 (`a_first_bound_of_error`, LApp `[H32]`, family-local)**: if `W.normFirst ≤ B`,
then `|W.aFirst - (1 - 1 / 4^k) * Re E T| ≤ 2 B √ε`. -/
theorem a_first_bound_of_error [NeZero D] {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    {ε B : ℝ} (hP : TC.ErrLEOnFam2Zero P S p ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hF : W.normFirst ≤ B) :
    |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re| ≤ 2 * B * Real.sqrt ε := by
  calc |W.aFirst - (1 - 1 / (4 : ℝ) ^ k) * W.ET.re|
      ≤ 2 * Real.sqrt ε * W.normFirst := a_first_bound_norm_of_error W hP hp
    _ ≤ 2 * Real.sqrt ε * B := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = 2 * B * Real.sqrt ε := by ring

/-- **C44, Case 8 (two-list form, LApp `[H32]`, family-local)**: for `HP : TC.HighParams cs k` and
`W : WeightData S HP.p P`, if `W.normFirst ≤ C * (HP.b * √HP.β)`, then
`|W.aFirst - HP.κ * Re E T| ≤ 2 C (HP.b √HP.β) √ε`. -/
theorem a_first_bound_twoList_of_error [NeZero D] {S : TC.Sectors k D} {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (W : WeightData S HP.p P) {ε C : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (hF : W.normFirst ≤ C * (HP.b * Real.sqrt HP.β)) :
    |W.aFirst - HP.κ * W.ET.re| ≤ 2 * C * (HP.b * Real.sqrt HP.β) * Real.sqrt ε := by
  simpa [TC.HighParams.κ, mul_assoc] using a_first_bound_of_error W hP (highP_mem_Icc HP) hF

end TableAndBound

end

end Indefinite.LC
