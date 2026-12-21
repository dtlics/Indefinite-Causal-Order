import Indefinite.LCPhaseA

/-!
# Regime-2 phase bound: `phase_distinct`, `phase_same_slot`, and `eq:phase` (`LCPhase`)

Claim C42 (eq. `(phase)`, LApp `[H20]`) of the high-range lower bound (`b ≥ n`): varying the mark
output rotation `W_h ↦ W_h e^{iz(-1)^h L}` in order *first* at `τ = 0` relates the weighted mark
score `a_*` to the ordinary-call input correlation `T`, yielding

  `p / 2 - 2 C √(p b ε) ≤ (p / (1 - p)) Re E T`   and   `(1 - p) (1 / 2 - 2 C √(b ε / p)) ≤ Re E T`.

This file imports and re-exports `Indefinite.LCPhaseA` (`phaseGen`, `phaseResponseSetting`,
`phase_output`).  Consumers (`TCRegimeHigh`) import `Indefinite.LCPhase` only.

**Paper.**  Appendix B (`sections/force.tex`, `sec:follow`, eq. `(phase)`):
* Output term (`LCPhaseA.phase_output`): `i a_*`.
* Circuit term, distinct slots (`phase_distinct`): for `s ≠ i`, the term vanishes by the last fair
  sign (`x_s` for `i < s`, `x_i` for `s < i`).
* Circuit term, same slot (`phase_same_slot`, FL-20): at the same `A`-slot `s`, the derivative
  inserts `i x_s Lᵀ_{v_s} Z_h` on the mark branch (amplitude `√p`); the signs `x_s` and Paulis
  `Lᵀ_{v_s}` cancel, leaving `i p` times the input-register correlation, while the ordinary
  outward branch (amplitude `√(1 - p)`, coin `2 o_s → 1`) stores the same input in `u_s` and uses
  the same `J_s(R)` from earlier samples, giving `⟨v_first | Z_{h'} 𝒟_W v_first⟩ = i (p / (1 - p)) T`.
* Eq. `(response)` (`LCResponse.ResponseSetting.response_bound`) with `a_* ≥ p / 2` and
  `‖M_W w_first‖₂ + ‖𝒟_W v_first‖₂ ≤ C √(p b)` gives eq. `(phase)` (`phase`, `phase_re_ET`).

**Plan.**  Tier C outline Part 5.3 (row `LCPhase`: imports `TCInterfaces`, LC C42 /
`[H20]`, FL-20), resolution R16 (`LAppMarkW` proves `[H19]`; `LCPhase` proves `[H20]`);
lower-bound outline C42 (1.G and 2.D, steps 2–6), FL-20, §5.4 (`LCPhase`: `phase_output`,
`phase_distinct`, `phase_same_slot`, `phase`); lower-bound appendix outline `[H20]`, `[H34]`, §5.4
(`LAppMarkW.eq_phase`).  Consumer: `TCRegimeHigh` (uses `phase` / `phase_re_ET` with
`TC.HighParams.h34_arith`).

## Contents

* Centering of the `W`-variation derivative and test: `phase_dVA_w_fairSignDeriv`,
  `phase_derivW_centeredIns` (L2, proved), `phase_BW_centeredTest` (L1).
* **`phase_distinct`** (C42.2, proved): cross-slot terms (`s ≠ i`) vanish; corollary
  `phase_circuit_eq_diag` (proved).
* Same-slot computation (C42.3–5, FL-20): `phase_Tθ_coeff_eq_compressRefEnvSet_slotsLT` (coin
  average C40(a) + sample cancellation on slots `> s`), `phase_same_slot_compress` (the exact
  slot-level operator ratio `(1 - p) • (mark W-deriv) = (i p) • (ord Π_0 Z_h)`),
  `phase_same_slot_mul` (denominator-free form for all `p ∈ [0, 1]`), **`phase_same_slot`**
  (proved for `0 ≤ p < 1`), and `phase_circuit_integral` (proved).
* **`phase`** (C42 / `[H20]`, proved): `phase_abs` (`|a_* - (p / (1 - p)) Re E T| ≤ 2 √ε W.normW`),
  `phase` (`p / 2 - 2 C √(p b ε) ≤ (p / (1 - p)) Re E T`), and `phase_re_ET`
  (`(1 - p) (1 / 2 - 2 C √(b ε / p)) ≤ Re E T`, directly feeding `TC.HighParams.h34_arith` in
  `TCRegimeHigh`).

## Conventions & edge cases

* `phase_same_slot` and `phase` require `hp0 : 0 ≤ p` and `hp1 : p < 1` (at `p = 1`, `1 - p = 0`
  makes `p / (1 - p) = 0` in Lean while the LHS can be nonzero; `phase_same_slot_mul` holds for
  all `p ∈ [0, 1]` including `p = 1`).
* `phase_re_ET` additionally requires `0 < p` (to divide by `p / (1 - p)`) and `0 ≤ b` (for
  `√(p b ε) / p = √(b ε / p)`).  Both hold for every `TC.HighParams` (`HP.p_pos`, `HP.p_le_half`,
  `HP.b_pos`).
* Every statement holds for all `k : ℕ` (including `k = 0`) and all `P.L : ℕ` (including `0`).

## Main lemmas and proof routes

The following five lemmas lead to `phase_distinct`, `phase_same_slot`, `phase_abs`,
`phase` and `phase_re_ET`.

1. `phase_dVA_w_fairSignDeriv`: take the involution `σ : Equiv.Perm (Lab2 k)` sending
   `.mark f u v ↦ .mark (f + 1) u v` and fixing `.ord`, `.bot`, `.unused`.  For `l` non-mark,
   `krausOf (dVA_w S p L θ) l = 0` (by `markProj k`).  For `l = .mark f u v`,
   `krausOf (boxA2 S p 0 0 0 θ) l = branchA2 S p θ l` (`boxA2_tau_zero`) and
   `krausOf (dVA_w S p L θ) l = rotGen S .bot (gate2 θ.W) (pauli L) * branchA2 S p θ l`; computing
   `K_lᴴ K'_l` via `S.coreOp_mul_coreOp`, `conjTranspose_gate2_mul` and
   `flowSign (h + (f + 1)) = - flowSign (h + f)` negates the product.
2. `phase_BW_centeredTest`: if `P.pattern s ≠ false`, `W.BW L s = 0` (`centeredTest_zero`).  If
   `P.pattern s = false`, rewrite `W.BW L s` with `phase_BW_eq_compressRefEnvSet_slotsLT`.  Each
   `envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)` is `SuppLT (s : ℕ)`, so it commutes with
   `slotOp s` and `(slotOp s)ᴴ` (`liftRun_mul_slotOp`, `slotOp_conjTranspose_mul_liftRun`).  For
   the inner factor `envToRefEnv (wtMarkSignEnv s) * W.Jref s r * op1 (.slotOut s) (pauli L)ᵀ`,
   expand `(S_sᴴ * liftRun X * S_s) ω₁ ω₂` entrywise: only `l = inl (.mark f u v)` and
   `l' = inl (.mark f u' v')` survive; reindex `f ↦ f + 1`: `wtMarkSignEnv s` flips sign, while
   `W.Jref s r` (`W.Jref_expand`, `W.Ui_uSupp`, `USupp.dependsOnlyU`), `op1 (.slotOut s) _` and
   `K_{.mark f u v}ᴴ K_{.mark f u' v'}` are invariant under `f ↦ f + 1`.
3. `phase_Tθ_coeff_eq_compressRefEnvSet_slotsLT`: show `W.oEnv s r` commutes with `W.Jref s r`
   (from `W.Jref_expand`, `W.Ui_uSupp` and `wtOrdPart` depending only on `uSkel`) and is
   idempotent (`wtOrdProjReg_mul_self`, `wtEnvReg_mul`), rewrite `W.oEnv s r * W.Jref s r` as
   `W.oEnv s r * W.Jref s r * W.oEnv s r`, apply `W.coin_average s` (C40(a)), then apply
   `W.compressRefEnvSet_eq_of_subset` to reduce `Finset.univ.erase s` to `phaseSlotsLT P.L s`
   (using `W.c_past`, `W.Cu_past`, `W.Ui_uSupp`, `wtEnvReg_commute_of_ne`).
4. `phase_same_slot_compress`: entrywise on `Omega2 P k` (`slotOp_apply`, `liftRun_apply`,
   `liftData`, `boxA2_tau_zero`).  On both sides `S_sᴴ` and `S_s`/`∂S_s` force `κ₁ s = κ₂ s = none`
   and `m₁ = m₂`.  On the LHS, `wtMarkSignEnv s * W.Jref s r * op1 (.slotOut s) (pauli L)ᵀ`
   connects `inl (.mark f u v)` to `inl (.mark f u' v')`, with `W.Jref s r` factor independent of
   `(f, v)` by `W.Jref_expand` + `USupp.dependsOnlyU`; `K_{.mark f u v}ᴴ K'_{L, .mark f u' v'}` is
   `(2 * 2^k)⁻¹ * p * I * flowSign f * (pauli L) v v' • (S.pathProj .zero * S.Zh * S.dataOp (single u u' 1))`;
   summing `f` gives `2` (`flowSign_mul_self`), summing `v, v'` gives
   `(pauli L * pauli L).trace = 2^k`, and averaging over `L : PIdx k` gives `1`, total factor
   `I * p`.  On the RHS, `wtOrdProjEnv s * W.Jref s r` connects `inl (.ord f u v)` to
   `inl (.ord f u' v)` with the *same* `W.Jref s r` entry (`USupp.dependsOnlyU`, matching `.ord`
   and `.mark`); right-multiplying by `S.pathProj .zero * S.Zh` kills the return piece of
   `branchA2 (.ord f u' v)` and left-multiplying by `K_{.ord f u v}ᴴ` kills its return piece,
   leaving `(2 * 2^k)⁻¹ * (1 - p) • (S.pathProj .zero * S.Zh * S.dataOp (single u u' 1))`;
   summing `f` and `v` gives `1 - p`.
5. `phase_same_slot_mul`: rewrite the LHS with `phase_circuit_eq_diag` and `W.Tθ θ` by unfolding
   `WeightData.Tθ`.  For each `s ∈ slotsA P`: rewrite `W.BW L s` with
   `phase_BW_eq_compressRefEnvSet_slotsLT` and the `Tθ` coefficient with
   `phase_Tθ_coeff_eq_compressRefEnvSet_slotsLT` (using `outRefOp_refZh'_eq_lift`); cancel
   backwards after slot `s` on both sides using `cancel_backwards` at `τ = s + 1` (with
   `phase_suppLE_BW`, `suppLE_compressRefEnvSet`, `insLocal_insAt`, `keepsBlank_slotOp`), peel
   off slot `s` with `history_succ`, `runHist_succ`, `conjTranspose_midOp_mul_liftRun_mul_midOp`,
   `runHist_congr`, commute `sampEnvSet (phaseSlotsLT P.L s) r` (`SuppLT s`) out of `S_s` and
   `∂S_s`, and apply `phase_same_slot_compress`.

Private helpers go in the namespace `Indefinite.LC.LCPhaseAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Centering of the `W`-derivative and `W`-test (C42.2) -/

section Centering

variable {k D : ℕ}

namespace LCPhaseAux

variable {k D : ℕ}

theorem flowSign_add (h f : Fin 2) : flowSign (h + f) = flowSign h * flowSign f := by
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  fin_cases h <;> fin_cases f <;> norm_num [flowSign, h11]

theorem star_amp2_mul_amp2 (k : ℕ) : star (amp2 k) * amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  have hst : star (amp2 k) = amp2 k := by simp [amp2]
  rw [hst, amp2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

theorem star_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

theorem fin2_add_cancel_right (h h' f : Fin 2) : h + f = h' + f ↔ h = h' := by
  fin_cases h <;> fin_cases h' <;> fin_cases f <;> decide

theorem sum_coreOp_path0_data (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) A =
      S.pathProj .zero * S.dataOp A := by
  rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid, LCPhaseAAux.single_zero_add_single_one,
    TC.Sectors.pathProj, S.coreOp_mul_dataOp, Matrix.one_mul]

theorem sum_coreOp_path0_Zh_data (S : TC.Sectors k D) (A : CMatrix (TC.Dat k)) :
    ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) A =
      S.pathProj .zero * S.Zh * S.dataOp A := by
  have h1 : S.pathProj .zero * S.Zh * S.dataOp A =
      S.coreOp (Matrix.single .zero .zero 1) !![1, 0; 0, -1] A := by
    rw [TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, Matrix.one_mul,
      S.coreOp_mul_dataOp, Matrix.one_mul]
  rw [h1, Fin.sum_univ_two, ← TC.Sectors.coreOp_smul_mid, ← TC.Sectors.coreOp_smul_mid,
    ← TC.Sectors.coreOp_add_mid]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flowSign]

theorem krausOf_boxA2_tau_zero (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (boxA2 S p 0 0 0 θ) l = branchA2 S p θ l := by
  rw [boxA2_tau_zero]; rfl

theorem krausOf_dVA_w (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) (l : Lab2 k) :
    TC.krausOf (dVA_w S p L θ) l =
      if l.isMark then rotGen S .bot (gate2 θ.W) (pauli L) * branchA2 S p θ l else 0 := by
  ext x y
  rw [TC.krausOf_apply, dVA_w, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, markProj, Matrix.diagonal_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · by_cases hl : l.isMark
    · simp only [hl, ↓reduceIte, mul_one, ← TC.krausOf_apply (boxA2 S p 0 0 0 θ),
        krausOf_boxA2_tau_zero, Matrix.mul_apply]
    · simp [hl]
  · intro l' _ hl'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hl']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem branchA2_mark_adj_mul_branchA2_mark (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k)
    (f : Fin 2) (u v u' v' : TC.Dat k) :
    (branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ (.mark f u' v') =
      if v = v' then
        (star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) •
          (S.pathProj .zero * S.dataOp (Matrix.single u u' 1))
      else 0 := by
  have hsc : star (amp2 k * (Real.sqrt p : ℂ)) * (amp2 k * (Real.sqrt p : ℂ)) =
      star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) := by
    rw [star_mul']; ring
  simp only [branchA2, smul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have hfw : (flipWire S .zero .bot f (gate2 θ.W) 1 v u)ᴴ *
      flipWire S .zero .bot f (gate2 θ.W) 1 v' u' =
      if v = v' then S.pathProj .zero * S.dataOp (Matrix.single u u' 1) else 0 := by
    rw [flipWire, flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
    calc ∑ h : Fin 2, (S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
            (gate2 θ.W (h + f) * Matrix.single v u 1 * 1))ᴴ *
            ∑ h' : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h' + f) h' 1)
              (gate2 θ.W (h' + f) * Matrix.single v' u' 1 * 1)
        = ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (Matrix.single u v 1 * Matrix.single v' u' 1) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h]
          · simp only [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
              Matrix.conjTranspose_mul, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_same, mul_one]
            congr 1
            rw [Matrix.mul_assoc (Matrix.single u v 1), ← Matrix.mul_assoc (gate2 θ.W (h + f))ᴴ,
              conjTranspose_gate2_mul, Matrix.one_mul]
          · intro h' _ hh'
            have hne : h + f ≠ h' + f := mt (fin2_add_cancel_right h h' f).mp (Ne.symm hh')
            simp [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ hne]
          · intro hh; exact absurd (Finset.mem_univ _) hh
      _ = if v = v' then S.pathProj .zero * S.dataOp (Matrix.single u u' 1) else 0 := by
          by_cases hv : v = v'
          · subst hv
            simp only [↓reduceIte, Matrix.single_mul_single_same, mul_one, sum_coreOp_path0_data]
          · simp only [hv, ↓reduceIte, Matrix.single_mul_single_of_ne _ _ _ _ hv,
              TC.Sectors.coreOp_zero_right, Finset.sum_const_zero]
  rw [hfw]
  split_ifs
  · congr 1; rw [star_mul']; ring
  · simp

theorem branchA2_mark_adj_mul_rotGen_mark (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k)
    (f : Fin 2) (u v u' v' : TC.Dat k) :
    (branchA2 S p θ (.mark f u v))ᴴ *
        (rotGen S .bot (gate2 θ.W) (pauli L) * branchA2 S p θ (.mark f u' v')) =
      (star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
        Complex.I * (flowSign f : ℂ) * pauli L v v') •
        (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) := by
  have hsc : star (amp2 k * (Real.sqrt p : ℂ)) * (amp2 k * (Real.sqrt p : ℂ)) =
      star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) := by
    rw [star_mul']; ring
  have hrot : rotGen S .bot (gate2 θ.W) (pauli L) * flipWire S .zero .bot f (gate2 θ.W) 1 v' u' =
      ∑ h : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
        ((Complex.I * (flowSign (h + f) : ℂ)) •
          (gate2 θ.W (h + f) * pauli L * Matrix.single v' u' 1)) := by
    rw [rotGen, flipWire, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h + f)]
    · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one, Pi.one_apply, Matrix.mul_one,
        ← TC.Sectors.coreOp_smul_right]
      refine congrArg (S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)) ?_
      refine congrArg ((Complex.I * (flowSign (h + f) : ℂ)) • ·) ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gate2 θ.W (h + f))ᴴ, conjTranspose_gate2_mul, Matrix.one_mul]
    · intro h' _ hh'
      rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have hmid : (flipWire S .zero .bot f (gate2 θ.W) 1 v u)ᴴ *
      (rotGen S .bot (gate2 θ.W) (pauli L) * flipWire S .zero .bot f (gate2 θ.W) 1 v' u') =
      (Complex.I * (flowSign f : ℂ) * pauli L v v') •
        (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) := by
    rw [hrot, flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
    calc ∑ h : Fin 2, (S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
            (gate2 θ.W (h + f) * Matrix.single v u 1 * 1))ᴴ *
            ∑ h' : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h' + f) h' 1)
              ((Complex.I * (flowSign (h' + f) : ℂ)) •
                (gate2 θ.W (h' + f) * pauli L * Matrix.single v' u' 1))
        = ∑ h : Fin 2, (Complex.I * (flowSign f : ℂ) * pauli L v v') •
            ((flowSign h : ℂ) •
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u u' 1)) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h]
          · simp only [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
              Matrix.conjTranspose_mul, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_same, mul_one, Matrix.mul_smul, TC.Sectors.coreOp_smul_right,
              smul_smul]
            have hdata : Matrix.single u v 1 * (gate2 θ.W (h + f))ᴴ *
                (gate2 θ.W (h + f) * pauli L * Matrix.single v' u' 1) =
                pauli L v v' • Matrix.single u u' 1 := by
              calc Matrix.single u v 1 * (gate2 θ.W (h + f))ᴴ *
                      (gate2 θ.W (h + f) * pauli L * Matrix.single v' u' 1)
                  = Matrix.single u v 1 * ((gate2 θ.W (h + f))ᴴ * gate2 θ.W (h + f)) *
                      pauli L * Matrix.single v' u' 1 := by simp only [Matrix.mul_assoc]
                _ = Matrix.single u v 1 * pauli L * Matrix.single v' u' 1 := by
                      rw [conjTranspose_gate2_mul, Matrix.mul_one]
                _ = pauli L v v' • Matrix.single u u' 1 := by
                      rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
                        smul_eq_mul, mul_one]
            rw [hdata, TC.Sectors.coreOp_smul_right, smul_smul, flowSign_add]
            congr 1; push_cast; ring
          · intro h' _ hh'
            have hne : h + f ≠ h' + f := mt (fin2_add_cancel_right h h' f).mp (Ne.symm hh')
            simp [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ hne]
          · intro hh; exact absurd (Finset.mem_univ _) hh
      _ = (Complex.I * (flowSign f : ℂ) * pauli L v v') •
            (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) := by
          rw [← Finset.smul_sum, sum_coreOp_path0_Zh_data]
  simp only [branchA2, smul_smul, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    smul_smul, hmid]
  congr 1; rw [star_mul']; ring

theorem branchA2_ord_adj_mul_ord_path0_Zh (S : TC.Sectors k D) (p : ℝ) (θ : Theta2 k)
    (f : Fin 2) (u v u' : TC.Dat k) :
    (branchA2 S p θ (.ord f u v))ᴴ *
        (branchA2 S p θ (.ord f u' v) * (S.pathProj .zero * S.Zh)) =
      (star (amp2 k) * amp2 k * (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) •
        (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) := by
  have hsc : star (amp2 k * (Real.sqrt (1 - p) : ℂ)) * (amp2 k * (Real.sqrt (1 - p) : ℂ)) =
      star (amp2 k) * amp2 k * (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) := by
    rw [star_mul']; ring
  have hR : branchA2 S p θ (.ord f u' v) * (S.pathProj .zero * S.Zh) =
      (amp2 k * (Real.sqrt (1 - p) : ℂ)) •
        ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
            ((gate2 θ.G (h + f))ᴴ * Matrix.single v u' 1) := by
    have hp1 : flipWire S .one .zero f (gate2 θ.U) 1 u' v * (S.pathProj .zero * S.Zh) = 0 := by
      rw [← Matrix.mul_assoc,
        LCPhaseAAux.flipWire_mul_pathProj_of_ne S .one .zero .zero (by decide), Matrix.zero_mul]
    have hp0 : flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u' *
        (S.pathProj .zero * S.Zh) =
        ∑ h : Fin 2, (flowSign h : ℂ) •
          S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
            ((gate2 θ.G (h + f))ᴴ * Matrix.single v u' 1) := by
      rw [flipWire, TC.Sectors.pathProj, TC.Sectors.Zh, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [S.coreOp_mul_qubitOp, Matrix.one_mul, S.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one, Matrix.mul_one, Pi.one_apply, Matrix.mul_one]
      have hsingle : Matrix.single (h + f) h (1 : ℂ) * !![1, 0; 0, -1] =
          (flowSign h : ℂ) • Matrix.single (h + f) h 1 := by
        ext i j; fin_cases h <;> fin_cases f <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.single_apply, flowSign]
      rw [hsingle, TC.Sectors.coreOp_smul_mid]
    simp only [branchA2, Matrix.smul_mul, Matrix.add_mul, hp1, add_zero, hp0, smul_smul]
  rw [hR]
  have hret_kill : (flipWire S .one .zero f (gate2 θ.U) 1 u v)ᴴ *
      ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
          ((gate2 θ.G (h + f))ᴴ * Matrix.single v u' 1) = 0 := by
    rw [flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [Matrix.mul_smul, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
      TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show TC.Path.zero ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, smul_zero]
  have hout : (flipWire S .zero .one f (fun h => (gate2 θ.G h)ᴴ) 1 v u)ᴴ *
      ∑ h : Fin 2, (flowSign h : ℂ) •
        S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
          ((gate2 θ.G (h + f))ᴴ * Matrix.single v u' 1) =
      S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1) := by
    rw [flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
    calc ∑ h : Fin 2, (S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
            ((gate2 θ.G (h + f))ᴴ * Matrix.single v u 1 * 1))ᴴ *
            ∑ h' : Fin 2, (flowSign h' : ℂ) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h' + f) h' 1)
                ((gate2 θ.G (h' + f))ᴴ * Matrix.single v u' 1)
        = ∑ h : Fin 2, (flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              (Matrix.single u u' 1) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h]
          · simp only [Matrix.mul_smul, TC.Sectors.conjTranspose_coreOp,
              Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose,
              TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
            congr 2
            calc Matrix.single u v 1 * gate2 θ.G (h + f) *
                    ((gate2 θ.G (h + f))ᴴ * Matrix.single v u' 1)
                = Matrix.single u v 1 * (gate2 θ.G (h + f) * (gate2 θ.G (h + f))ᴴ) *
                    Matrix.single v u' 1 := by simp only [Matrix.mul_assoc]
              _ = Matrix.single u v 1 * Matrix.single v u' 1 := by
                    rw [gate2_mul_conjTranspose, Matrix.mul_one]
              _ = Matrix.single u u' 1 := by rw [Matrix.single_mul_single_same, mul_one]
          · intro h' _ hh'
            have hne : h + f ≠ h' + f := mt (fin2_add_cancel_right h h' f).mp (Ne.symm hh')
            simp [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ hne]
          · intro hh; exact absurd (Finset.mem_univ _) hh
      _ = S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1) := sum_coreOp_path0_Zh_data S _
  simp only [branchA2, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_smul, smul_smul, hret_kill, add_zero, hout]
  congr 1; ring

theorem slotOp_adj_liftRun_slotOp_liftData_apply
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    {s : Fin P.L} (hs : P.pattern s = false)
    (VA₁ VA₂ : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (VB₁ VB₂ : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    (Y : CMatrix (RefEnv2 P.L k)) (G : CMatrix (Fin D)) (ω₁ ω₂ : Omega2 P k) :
    ((slotOp P (Ref k) VA₁ VB₁ s)ᴴ * liftRun P Y *
        (slotOp P (Ref k) VA₂ VB₂ s * liftData P (Ref k) (Lab2 k) (Lab2 k) G)) ω₁ ω₂ =
      if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.2 s = none ∧ ω₂.2.2 s = none then
        ∑ l : Lab2 k, ∑ l' : Lab2 k,
          Y (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l'))) *
          ((TC.krausOf VA₁ l)ᴴ * (TC.krausOf VA₂ l' * G)) ω₁.1.1 ω₂.1.1
      else 0 := by
  rcases ω₁ with ⟨⟨x₁, m₁⟩, r₁, κ₁⟩
  rcases ω₂ with ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  have hSG : ∀ (α β : Omega2 P k),
      (slotOp P (Ref k) VA₂ VB₂ s * liftData P (Ref k) (Lab2 k) (Lab2 k) G) α β =
        if α.1.2 = β.1.2 ∧ α.2.1 = β.2.1 ∧ Function.update α.2.2 s none = β.2.2 then
          (α.2.2 s).elim 0 fun e =>
            (P.slotKraus (TC.krausOf VA₂) (TC.krausOf VB₂) s e * G) α.1.1 β.1.1
        else 0 := by
    rintro ⟨⟨a, ma⟩, ra, κa⟩ ⟨⟨b, mb⟩, rb, κb⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Fin D × P.Mem)]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem),
      Fintype.sum_prod_type (α₁ := Ref k) (α₂ := Env2 P.L k),
      slotOp_apply, liftData, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hcond : ma = mb ∧ ra = rb ∧ Function.update κa s none = κb
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      cases κa s with
      | none => simp
      | some e =>
        simp only [Option.elim_some, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single ma]
        · rw [Finset.sum_eq_single ra]
          · rw [Finset.sum_eq_single (Function.update κa s none)]
            · simp
            · intro κ' _ hκ'; simp [Ne.symm hκ']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hm']
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
      by_cases h1 : ma = m' ∧ ra = r' ∧ Function.update κa s none = κ'
      · have hne : ¬(m' = mb ∧ (r', κ') = (rb, κb)) := fun ⟨hm, hrκ⟩ => by
          have := Prod.mk.inj hrκ
          exact hcond ⟨h1.1.trans hm, h1.2.1.trans this.1, h1.2.2.trans this.2⟩
        by_cases hm : m' = mb
        · have : ¬(r' = rb ∧ κ' = κb) := fun ⟨hr, hκ⟩ => hne ⟨hm, Prod.ext hr hκ⟩
          simp [this]
        · simp [hm]
      · simp [h1]
  have hmid_val : ∀ (α : Omega2 P k),
      (liftRun P Y * (slotOp P (Ref k) VA₂ VB₂ s * liftData P (Ref k) (Lab2 k) (Lab2 k) G))
          α ((x₂, m₂), r₂, κ₂) =
        if α.1.2 = m₂ ∧ κ₂ s = none then
          ∑ e' : Lab2 k ⊕ Lab2 k,
            Y α.2 (r₂, Function.update κ₂ s (some e')) *
              (P.slotKraus (TC.krausOf VA₂) (TC.krausOf VB₂) s e' * G) α.1.1 x₂
        else 0 := by
    rintro ⟨⟨y, my⟩, ry, κy⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Fin D × P.Mem)]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem),
      Fintype.sum_prod_type (α₁ := Ref k) (α₂ := Env2 P.L k), liftRun_apply, hSG]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single my]
      · rw [Finset.sum_eq_single r₂]
        · by_cases hm : my = m₂
          · subst hm
            by_cases hκ₂ : κ₂ s = none
            · rw [if_pos ⟨rfl, hκ₂⟩]
              rw [(Fintype.sum_of_injective (fun o => Function.update κ₂ s o)
                (fun o₁ o₂ h => by simpa using congrFun h s) _ _
                (fun κ' hnot => by
                  have hne : Function.update κ' s none ≠ κ₂ := fun heq =>
                    hnot ⟨κ' s, by
                      funext i
                      by_cases hi : i = s
                      · subst hi; simp
                      · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm⟩
                  simp [hne])
                (fun _ => rfl)).symm, Fintype.sum_option]
              have hupd2 : Function.update κ₂ s none = κ₂ :=
                Function.update_eq_self_iff.mpr hκ₂.symm
              have hupd : Function.update (Function.update κ₂ s none) s none = κ₂ := by
                rw [Function.update_idem, hupd2]
              simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some,
                Function.update_idem, hupd2, Function.update_self, true_and, ↓reduceIte]
            · rw [if_neg (by simp [hκ₂])]
              refine Finset.sum_eq_zero fun κ' _ => ?_
              have hne : Function.update κ' s none ≠ κ₂ := fun heq =>
                hκ₂ (by have := congrFun heq s; simpa using this.symm)
              simp [hne]
          · rw [if_neg (by simp [hm])]
            exact Finset.sum_eq_zero fun κ' _ => by simp [hm]
        · intro r' _ hr'; exact Finset.sum_eq_zero fun κ' _ => by simp [hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hm']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Fin D × P.Mem)]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin D) (α₂ := P.Mem),
    Fintype.sum_prod_type (α₁ := Ref k) (α₂ := Env2 P.L k),
    Matrix.conjTranspose_apply, slotOp_apply, hmid_val]
  by_cases hcond : m₁ = m₂ ∧ κ₁ s = none ∧ κ₂ s = none
  · rcases hcond with ⟨rfl, hκ₁, hκ₂⟩
    rw [if_pos ⟨rfl, hκ₁, hκ₂⟩]
    have hsum_y : ∀ y : Fin D,
        ∑ m' : P.Mem, ∑ r' : Ref k, ∑ κ' : Env2 P.L k,
          star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' s none = κ₁ then
            (κ' s).elim 0 fun e => P.slotKraus (TC.krausOf VA₁) (TC.krausOf VB₁) s e y x₁
          else 0) *
          (if m' = m₁ ∧ κ₂ s = none then
            ∑ e' : Lab2 k ⊕ Lab2 k,
              Y (r', κ') (r₂, Function.update κ₂ s (some e')) *
                (P.slotKraus (TC.krausOf VA₂) (TC.krausOf VB₂) s e' * G) y x₂
          else 0) =
        ∑ l : Lab2 k, ∑ l' : Lab2 k,
          Y (r₁, Function.update κ₁ s (some (Sum.inl l)))
            (r₂, Function.update κ₂ s (some (Sum.inl l'))) *
          (star (TC.krausOf VA₁ l y x₁) * (TC.krausOf VA₂ l' * G) y x₂) := by
      intro y
      rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single r₁]
        · rw [(Fintype.sum_of_injective (fun o => Function.update κ₁ s o)
            (fun o₁ o₂ h => by simpa using congrFun h s) _ _
            (fun κ' hnot => by
              have hne : Function.update κ' s none ≠ κ₁ := fun heq =>
                hnot ⟨κ' s, by
                  funext i
                  by_cases hi : i = s
                  · subst hi; simp
                  · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm⟩
              simp [hne])
            (fun _ => rfl)).symm, Fintype.sum_option]
          have hupd1 : Function.update κ₁ s none = κ₁ :=
            Function.update_eq_self_iff.mpr hκ₁.symm
          have hupd : Function.update (Function.update κ₁ s none) s none = κ₁ := by
            rw [Function.update_idem, hupd1]
          simp only [Option.elim_none, star_zero, zero_mul, zero_add, Option.elim_some,
            Function.update_idem, hupd1, Function.update_self, hκ₂, and_self, ↓reduceIte,
            Fintype.sum_sum_type, TC.Protocol.slotKraus, hs,
            TC.Protocol.boxKraus_false_inl, TC.Protocol.boxKraus_false_inr,
            Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hm']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← Finset.mul_sum, Matrix.mul_apply]
    rfl
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
    by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' s none = κ₁
    · by_cases h2 : m' = m₂ ∧ κ₂ s = none
      · exfalso; apply hcond
        refine ⟨h1.1.symm.trans h2.1, ?_, h2.2⟩
        have := congrFun h1.2.2 s; simpa using this.symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

theorem test_mark_slot_apply {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (W : WeightData S p P) (s : Fin P.L) (r : Fin P.L → W.Sm) (A : CMatrix (TC.Dat k))
    (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k) (l l' : Lab2 k) :
    (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) A)
        (r₁, Function.update κ₁ s (some (Sum.inl l)))
        (r₂, Function.update κ₂ s (some (Sum.inl l'))) =
      match l, l' with
      | .mark f u v, .mark f' u' v' =>
        if f = f' then
          (flowSign f : ℂ) * A v v' *
            W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl (.ord 0 u 0))))
              (r₂, Function.update κ₂ s (some (Sum.inl (.ord 0 u' 0))))
        else 0
      | _, _ => 0 := by
  have hdiagL : ∀ (q₁ q₂ : RefEnv2 P.L k) (X : CMatrix (RefEnv2 P.L k)),
      (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * X) q₁ q₂ =
        wtMarkSignReg k (q₁.2 s) (q₁.2 s) * X q₁ q₂ := by
    intro ⟨rq1, κq1⟩ ⟨rq2, κq2⟩ X
    rw [Matrix.mul_apply, Finset.sum_eq_single (rq1, κq1)]
    · simp [envToRefEnv, Matrix.kroneckerMap_apply, wtMarkSignEnv, wtEnvReg_apply]
    · intro ⟨rq', κq'⟩ _ hne
      simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtMarkSignEnv,
        wtEnvReg_apply]
      by_cases hr : rq1 = rq'
      · subst hr
        by_cases hu : Function.update κq1 s none = Function.update κq' s none
        · have hj : κq1 s ≠ κq' s := fun hj => hne (Prod.ext rfl (by
            funext i
            by_cases hi : i = s
            · subst hi; exact hj.symm
            · have := congrFun hu i; simpa [Function.update_of_ne hi] using this.symm))
          simp [wtMarkSignReg, Matrix.diagonal_apply_ne _ hj]
        · simp [hu]
      · simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  set ℓ := (TC.HasData.outField (Lab := Lab2 k ⊕ Lab2 k) (k := k)).option
  have hmulR : ∀ (X : CMatrix (RefEnv2 P.L k)) (c' : Option (Lab2 k ⊕ Lab2 k)),
      (X * (wtRefEnvRegs P.L k).op1 (.slotOut s) A)
          (r₁, Function.update κ₁ s (some (Sum.inl l)))
          (r₂, Function.update κ₂ s c') =
        ∑ c : Option (Lab2 k ⊕ Lab2 k),
          X (r₁, Function.update κ₁ s (some (Sum.inl l))) (r₂, Function.update κ₂ s c) *
            ℓ.op A c c' := by
    intro X c'
    rw [wtRefEnvRegs_op1_slotOut, LCPhaseAAux.wtEnvRegs_op1_slotOut_eq_wtEnvReg,
      Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Ref k), Finset.sum_eq_single r₂]
    · refine (Fintype.sum_of_injective (Function.update κ₂ s)
        (fun a b h => by simpa using congrFun h s) _ _ (fun κ' hnot => ?_) (fun c => ?_)).symm
      · have hne : Function.update κ' s none ≠ Function.update (Function.update κ₂ s c') s none := by
          intro heq; apply hnot; refine ⟨κ' s, ?_⟩
          funext i
          by_cases hi : i = s
          · subst hi; simp
          · have := congrFun heq i; simpa [Function.update_of_ne hi] using this.symm
        simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply, Function.update_idem]
        rw [if_neg (by simpa [Function.update_idem] using hne), mul_zero]
      · simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
          wtEnvReg_apply, Function.update_idem, ↓reduceIte, Function.update_self]
        rfl
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun _ _ => by simp [envToRefEnv, Matrix.kroneckerMap_apply, hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, hdiagL, hmulR]
  simp only [Function.update_self, wtMarkSignReg, Matrix.diagonal_apply]
  cases l with
  | ord _ _ _ => simp [wtMarkPart]
  | bot => simp [wtMarkPart]
  | unused => simp [wtMarkPart]
  | mark f u v =>
    simp only [wtMarkPart]
    have hlink_none : ∀ (c c' : Option (Lab2 k ⊕ Lab2 k)), ℓ.get c' = none → ℓ.op A c c' = 0 := by
      intro c c' hg; rw [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hg]; rfl
    cases l' with
    | bot =>
      have : ∀ c, ℓ.op A c (some (Sum.inl .bot)) = 0 := fun c => hlink_none c _ rfl
      simp [this]
    | unused =>
      have : ∀ c, ℓ.op A c (some (Sum.inl .unused)) = 0 := fun c => hlink_none c _ rfl
      simp [this]
    | ord f' u' v' =>
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_)
      cases c with
      | none =>
        rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get none = none)]; simp
      | some e =>
        rcases e with eo | eo
        · cases eo with
          | ord fo uo vo =>
            have hz := LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂
              (l₁ := .mark f u v) (l₂ := .ord fo uo vo) (by simp [uSkel])
            simp [hz]
          | mark fo uo vo =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
              (rfl : ℓ.get _ = some v')]
            simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
          | bot =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
          | unused =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
        · cases eo with
          | ord fo uo vo =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
              (rfl : ℓ.get _ = some v')]
            simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
          | mark fo uo vo =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
              (rfl : ℓ.get _ = some v')]
            simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
          | bot =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
          | unused =>
            rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
    | mark f' u' v' =>
      dsimp only
      rw [Finset.sum_eq_single (some (Sum.inl (.mark f' u' v)))]
      · have hop : ℓ.op A (some (Sum.inl (.mark f' u' v))) (some (Sum.inl (.mark f' u' v'))) =
            A v v' := by
          rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some v)
            (rfl : ℓ.get _ = some v')]
          simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
        rw [hop]
        by_cases hf : f = f'
        · subst hf
          simp only [↓reduceIte]
          rw [LCPhaseAAux.Jref_apply_slot_eq_of_uVal W s r r₁ r₂ κ₁ κ₂
            (l₁ := .mark f u v) (l₂ := .mark f u' v)
            (l₁' := .ord 0 u 0) (l₂' := .ord 0 u' 0) rfl rfl rfl rfl]
          ring
        · simp only [hf, ↓reduceIte]
          have hz := LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂
            (l₁ := .mark f u v) (l₂ := .mark f' u' v) (by simp [uSkel, hf])
          rw [hz, zero_mul, mul_zero]
      · intro c _ hc
        cases c with
        | none =>
          rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get none = none)]; simp
        | some e =>
          rcases e with eo | eo
          · cases eo with
            | mark fo uo vo =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
                (rfl : ℓ.get _ = some v')]
              by_cases hfuv : fo = f' ∧ uo = u'
              · rcases hfuv with ⟨rfl, rfl⟩
                have hvne : vo ≠ v := fun hv => hc (by rw [hv])
                have hz := LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂
                  (l₁ := .mark f u v) (l₂ := .mark fo uo vo) (by simp [uSkel, hvne.symm])
                simp [hz]
              · have hne_set : ℓ.set (some (Sum.inl (.mark fo uo vo))) v' ≠
                    some (Sum.inl (.mark f' u' v')) := by
                  simp only [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option,
                    Lab2.vField, Option.map_some, Sum.map_inl, ne_eq, Option.some.injEq,
                    Sum.inl.injEq, Lab2.mark.injEq, and_true]
                  exact hfuv
                simp [hne_set]
            | ord fo uo vo =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
                (rfl : ℓ.get _ = some v')]
              simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
            | bot =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
            | unused =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
          · cases eo with
            | ord fo uo vo =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
                (rfl : ℓ.get _ = some v')]
              simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
            | mark fo uo vo =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get (rfl : ℓ.get _ = some vo)
                (rfl : ℓ.get _ = some v')]
              simp [ℓ, TC.HasData.outField, TC.Lens.sum, TC.Lens.option, Lab2.vField]
            | bot =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
            | unused =>
              rw [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (rfl : ℓ.get _ = none)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h

theorem test_ord_slot_apply {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (W : WeightData S p P) (s : Fin P.L) (r : Fin P.L → W.Sm)
    (r₁ r₂ : Ref k) (κ₁ κ₂ : Env2 P.L k) (l l' : Lab2 k) :
    (envToRefEnv (wtOrdProjEnv (L := P.L) (k := k) s) * W.Jref s r)
        (r₁, Function.update κ₁ s (some (Sum.inl l)))
        (r₂, Function.update κ₂ s (some (Sum.inl l'))) =
      match l, l' with
      | .ord f u v, .ord f' u' v' =>
        if f = f' ∧ v = v' then
          W.Jref s r (r₁, Function.update κ₁ s (some (Sum.inl (.ord 0 u 0))))
            (r₂, Function.update κ₂ s (some (Sum.inl (.ord 0 u' 0))))
        else 0
      | _, _ => 0 := by
  have hdiagL : ∀ (q₁ q₂ : RefEnv2 P.L k) (X : CMatrix (RefEnv2 P.L k)),
      (envToRefEnv (wtOrdProjEnv (L := P.L) (k := k) s) * X) q₁ q₂ =
        wtOrdProjReg k (q₁.2 s) (q₁.2 s) * X q₁ q₂ := by
    intro ⟨rq1, κq1⟩ ⟨rq2, κq2⟩ X
    rw [Matrix.mul_apply, Finset.sum_eq_single (rq1, κq1)]
    · simp [envToRefEnv, Matrix.kroneckerMap_apply, wtOrdProjEnv, wtEnvReg_apply]
    · intro ⟨rq', κq'⟩ _ hne
      simp only [envToRefEnv, Matrix.kroneckerMap_apply, Matrix.one_apply, wtOrdProjEnv,
        wtEnvReg_apply]
      by_cases hr : rq1 = rq'
      · subst hr
        by_cases hu : Function.update κq1 s none = Function.update κq' s none
        · have hj : κq1 s ≠ κq' s := fun hj => hne (Prod.ext rfl (by
            funext i
            by_cases hi : i = s
            · subst hi; exact hj.symm
            · have := congrFun hu i; simpa [Function.update_of_ne hi] using this.symm))
          simp [wtOrdProjReg, Matrix.diagonal_apply_ne _ hj]
        · simp [hu]
      · simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiagL]
  simp only [Function.update_self, wtOrdProjReg, Matrix.diagonal_apply]
  cases l with
  | mark _ _ _ => simp [wtOrdPart]
  | bot => simp [wtOrdPart]
  | unused => simp [wtOrdPart]
  | ord f u v =>
    simp only [wtOrdPart, Option.isSome_some, ↓reduceIte, one_mul]
    cases l' with
    | mark f' u' v' =>
      exact LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂ (by simp [uSkel])
    | bot =>
      exact LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂ (by simp [uSkel])
    | unused =>
      exact LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂ (by simp [uSkel])
    | ord f' u' v' =>
      by_cases hfv : f = f' ∧ v = v'
      · rcases hfv with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact LCPhaseAAux.Jref_apply_slot_eq_of_uVal W s r r₁ r₂ κ₁ κ₂ rfl rfl rfl rfl
      · simp only [hfv, ↓reduceIte]
        exact LCPhaseAAux.Jref_apply_slot_zero_of_uSkel_ne W s r r₁ r₂ κ₁ κ₂
          (by simp [uSkel]; tauto)

theorem keepsBlank_slotOp_mul_liftData'
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (VA : Matrix (Fin D × Lab2 k) (Fin D) ℂ) (VB : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
    (s : Fin P.L) (G : CMatrix (Fin D)) :
    KeepsBlank P s (slotOp P (Ref k) VA VB s * liftData P (Ref k) (Lab2 k) (Lab2 k) G) := by
  intro x hx j hj
  have hjs : j ≠ s := fun h => by subst h; exact absurd hj (Nat.not_succ_le_self _)
  have hcomm_lift : blankProj P (Ref k) (Lab2 k) (Lab2 k) j *
        liftData P (Ref k) (Lab2 k) (Lab2 k) G =
      liftData P (Ref k) (Lab2 k) (Lab2 k) G * blankProj P (Ref k) (Lab2 k) (Lab2 k) j := by
    ext ω' ω
    simp only [blankProj, Matrix.mul_diagonal, Matrix.diagonal_mul, liftData,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h2 : ω'.2 = ω.2
    · rw [h2]; split_ifs <;> simp
    · simp [h2]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← slotOp_mul_blankProj_of_ne P VA VB hjs, Matrix.mul_assoc,
    hcomm_lift, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    hx j (Nat.le_of_succ_le hj)]

theorem liftRun_sum {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    {ι : Type*} (t : Finset ι) (f : ι → CMatrix (RefEnv2 P.L k)) :
    liftRun P (∑ i ∈ t, f i) = ∑ i ∈ t, liftRun P (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [liftRun_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftRun_add, ih]

theorem dotProduct_midOp_liftRun_midOp
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (s : Fin P.L)
    (X : CMatrix (RefEnv2 P.L k)) (v₁ v₂ : Omega2 P k → ℂ) :
    star (midOp P (Ref k) (Lab2 k) (Lab2 k) s *ᵥ v₁) ⬝ᵥ
      (liftRun P X *ᵥ (midOp P (Ref k) (Lab2 k) (Lab2 k) s *ᵥ v₂)) =
    star v₁ ⬝ᵥ (liftRun P X *ᵥ v₂) := by
  calc star (midOp P (Ref k) (Lab2 k) (Lab2 k) s *ᵥ v₁) ⬝ᵥ
        (liftRun P X *ᵥ (midOp P (Ref k) (Lab2 k) (Lab2 k) s *ᵥ v₂))
      = (star v₁ ᵥ* (midOp P (Ref k) (Lab2 k) (Lab2 k) s)ᴴ) ⬝ᵥ
          ((liftRun P X * midOp P (Ref k) (Lab2 k) (Lab2 k) s) *ᵥ v₂) := by
        rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
    _ = star v₁ ⬝ᵥ (((midOp P (Ref k) (Lab2 k) (Lab2 k) s)ᴴ *
          (liftRun P X * midOp P (Ref k) (Lab2 k) (Lab2 k) s)) *ᵥ v₂) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    _ = star v₁ ⬝ᵥ (liftRun P X *ᵥ v₂) := by
        rw [← Matrix.mul_assoc, conjTranspose_midOp_mul_liftRun_mul_midOp]

theorem dotProduct_slotOp_liftRun
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (A B C : CMatrix (Omega2 P k)) (v : Omega2 P k → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ (C *ᵥ v)) = star v ⬝ᵥ ((Aᴴ * B * C) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]

theorem dotProduct_conj_mul_smul {α : Type*} [Fintype α]
    (c : ℂ) (K M : CMatrix α) (v : α → ℂ) :
    star v ⬝ᵥ ((c • (Kᴴ * M * K)) *ᵥ v) =
      star (K *ᵥ v) ⬝ᵥ ((c • M) *ᵥ (K *ᵥ v)) := by
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul]
  congr 1
  calc star v ⬝ᵥ ((Kᴴ * M * K) *ᵥ v)
      = star v ⬝ᵥ (Kᴴ *ᵥ (M *ᵥ (K *ᵥ v))) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star v ᵥ* Kᴴ) ⬝ᵥ (M *ᵥ (K *ᵥ v)) := Matrix.dotProduct_mulVec (star v) Kᴴ (M *ᵥ (K *ᵥ v))
    _ = star (K *ᵥ v) ⬝ᵥ (M *ᵥ (K *ᵥ v)) := by rw [Matrix.star_mulVec]

theorem trace_pauli_mul_self_dat (L : PIdx k) :
    ∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' * pauli L v v' = (2 ^ k : ℂ) := by
  have h : ∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' * pauli L v v' =
      (pauli L * pauli L).trace := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h, pauli_mul_self, Matrix.trace_one, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]

end LCPhaseAux

/-- **L2 for the `W`-variation**: flipping the mark coin `f ↦ f + 1` negates `K_lᴴ K'_l` for
every Pauli `L` (including `L = 0`). -/
theorem phase_dVA_w_fairSignDeriv (S : TC.Sectors k D) (p : ℝ) (L : PIdx k) (θ : Theta2 k) :
    FairSignDeriv (boxA2 S p 0 0 0 θ) (dVA_w S p L θ) := by
  let f : Lab2 k → Lab2 k
    | .mark c u v => .mark (c + 1) u v
    | l => l
  let σ : Equiv.Perm (Lab2 k) :=
    { toFun := f
      invFun := f
      left_inv := fun l => by cases l with
        | mark c u v => simp [f]; fin_cases c <;> decide
        | _ => rfl
      right_inv := fun l => by cases l with
        | mark c u v => simp [f]; fin_cases c <;> decide
        | _ => rfl }
  refine ⟨σ, fun l => ?_⟩
  cases l with
  | mark c u v =>
    change (TC.krausOf (boxA2 S p 0 0 0 θ) (.mark (c + 1) u v))ᴴ *
        TC.krausOf (dVA_w S p L θ) (.mark (c + 1) u v) =
      -((TC.krausOf (boxA2 S p 0 0 0 θ) (.mark c u v))ᴴ *
        TC.krausOf (dVA_w S p L θ) (.mark c u v))
    rw [LCPhaseAux.krausOf_boxA2_tau_zero, LCPhaseAux.krausOf_boxA2_tau_zero,
      LCPhaseAux.krausOf_dVA_w, LCPhaseAux.krausOf_dVA_w]
    simp only [Lab2.isMark, ↓reduceIte, LCPhaseAux.branchA2_mark_adj_mul_rotGen_mark]
    have hs : flowSign (c + 1) = -flowSign c := by
      have h11 : (1 : Fin 2) + 1 = 0 := by decide
      fin_cases c <;> norm_num [flowSign, h11]
    rw [hs, Complex.ofReal_neg, ← neg_smul]
    congr 1; ring
  | ord _ _ _ =>
    change (TC.krausOf (boxA2 S p 0 0 0 θ) (.ord _ _ _))ᴴ *
        TC.krausOf (dVA_w S p L θ) (.ord _ _ _) =
      -((TC.krausOf (boxA2 S p 0 0 0 θ) (.ord _ _ _))ᴴ *
        TC.krausOf (dVA_w S p L θ) (.ord _ _ _))
    simp [LCPhaseAux.krausOf_dVA_w, Lab2.isMark]
  | bot =>
    change (TC.krausOf (boxA2 S p 0 0 0 θ) .bot)ᴴ * TC.krausOf (dVA_w S p L θ) .bot =
      -((TC.krausOf (boxA2 S p 0 0 0 θ) .bot)ᴴ * TC.krausOf (dVA_w S p L θ) .bot)
    simp [LCPhaseAux.krausOf_dVA_w, Lab2.isMark]
  | unused =>
    change (TC.krausOf (boxA2 S p 0 0 0 θ) .unused)ᴴ * TC.krausOf (dVA_w S p L θ) .unused =
      -((TC.krausOf (boxA2 S p 0 0 0 θ) .unused)ᴴ * TC.krausOf (dVA_w S p L θ) .unused)
    simp [LCPhaseAux.krausOf_dVA_w, Lab2.isMark]

/-- At every `A`-slot `i`, the `W`-derivative insertion `∂_{W, L} S_i` is centered (L2). -/
theorem phase_derivW_centeredIns {S : TC.Sectors k D} {p : ℝ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (L : PIdx k) {i : Fin P.L}
    (hi : P.pattern i = false) (θ : Theta2 k) :
    CenteredIns P (boxA2 S p 0 0 0 θ) (boxB2 S θ) i
      (slotOp P (Ref k) (dVA_w S p L θ) 0 i) :=
  fairSign_deriv_centered P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (dVA_w S p L θ) 0
    (FairSignDeriv.slotBox_of_false P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hi 0
      (phase_dVA_w_fairSignDeriv S p L θ))

/-- Each slot coefficient `W.BW L s` is centered at slot `s` (L1, by the fair mark sign `x_s`). -/
theorem phase_BW_centeredTest {S : TC.Sectors k D} {p : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} (W : WeightData S p P)
    (L : PIdx k) (s : Fin P.L) (θ : Theta2 k) :
    CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) s (W.BW L s) := by
  by_cases hs : P.pattern s = false
  · rw [phase_BW_eq_compressRefEnvSet_slotsLT W L hs]
    unfold CenteredTest WeightData.compressRefEnvSet
    rw [LCPhaseAux.liftRun_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hlt : SuppLT (s : ℕ) (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) :=
      LCPhaseAAux.suppLT_envToRefEnv_sampEnvSet W
        (fun j hj => (Finset.mem_filter.mp hj).2) r
    rw [liftRun_mul, liftRun_mul,
      Matrix.mul_assoc (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ),
      ← Matrix.mul_assoc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ,
      slotOp_conjTranspose_mul_liftRun P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hlt.conjTranspose le_rfl,
      Matrix.mul_assoc _ _ (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s),
      Matrix.mul_assoc _ _ (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s),
      liftRun_mul_slotOp P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hlt le_rfl]
    suffices hmid : (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
          (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) *
        slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s = 0 by
      rw [liftRun_smul, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc (liftRun P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) *
          W.Jref s r * (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)),
        Matrix.mul_assoc (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ),
        ← Matrix.mul_assoc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ,
        ← Matrix.mul_assoc (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ,
        hmid, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
    ext ω₁ ω₂
    have h := LCPhaseAux.slotOp_adj_liftRun_slotOp_liftData_apply hs
      (boxA2 S p 0 0 0 θ) (boxA2 S p 0 0 0 θ) (boxB2 S θ) (boxB2 S θ)
      (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) 1 ω₁ ω₂
    rw [liftData_one, Matrix.mul_one] at h
    rw [h, Matrix.zero_apply]
    split_ifs with hcond
    · simp_rw [LCPhaseAux.test_mark_slot_apply W s r (pauli L)ᵀ,
        LCPhaseAux.krausOf_boxA2_tau_zero, Matrix.mul_one]
      rw [Lab2.sum_univ]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hinner : ∀ (f : Fin 2) (u v : TC.Dat k),
          ∑ l' : Lab2 k,
            (match Lab2.mark f u v, l' with
              | .mark f u v, .mark f' u' v' =>
                if f = f' then
                  (flowSign f : ℂ) * (pauli L)ᵀ v v' *
                    W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                else 0
              | _, _ => 0) *
            ((branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ l') ω₁.1.1 ω₂.1.1 =
          (flowSign f : ℂ) * ∑ u' : TC.Dat k,
            (pauli L)ᵀ v v *
              W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
              ((star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) •
                (S.pathProj .zero * S.dataOp (Matrix.single u u' 1))) ω₁.1.1 ω₂.1.1 := by
        intro f u v
        rw [Lab2.sum_univ]
        simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single f]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.sum_eq_single v]
          · simp only [↓reduceIte, LCPhaseAux.branchA2_mark_adj_mul_branchA2_mark]
            ring
          · intro v' _ hv'
            simp only [↓reduceIte, LCPhaseAux.branchA2_mark_adj_mul_branchA2_mark,
              if_neg (Ne.symm hv'), Matrix.zero_apply, mul_zero]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf']
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have hsum_eq : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              ∑ l' : Lab2 k,
                (match Lab2.mark f u v, l' with
                  | .mark f u v, .mark f' u' v' =>
                    if f = f' then
                      (flowSign f : ℂ) * (pauli L)ᵀ v v' *
                        W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                          (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                    else 0
                  | _, _ => 0) *
                ((branchA2 S p θ (.mark f u v))ᴴ * branchA2 S p θ l') ω₁.1.1 ω₂.1.1 =
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              (flowSign f : ℂ) * ∑ u' : TC.Dat k,
                (pauli L)ᵀ v v *
                  W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                    (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                  ((star (amp2 k) * amp2 k * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) •
                    (S.pathProj .zero * S.dataOp (Matrix.single u u' 1))) ω₁.1.1 ω₂.1.1 :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => hinner f u v
      rw [hsum_eq]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, Fin.sum_univ_two]
      norm_num [flowSign]
    · rfl
  · simp [CenteredTest, WeightData.BW, hs, liftRun_zero]

end Centering

/-! ### C42.2: Distinct slots vanish (`phase_distinct`) -/

section Distinct

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- **C42.2 (`phase_distinct`)**: for distinct slots `s ≠ i`, the cross-slot term between the
test `B^W_{L s}` at slot `s` and the `W`-derivative insertion at slot `i` vanishes (`i < s` by
`test_last` with `phase_BW_centeredTest`, `s < i` by `insertion_last` with
`phase_derivW_centeredIns`). -/
theorem phase_distinct (hp : p ∈ Set.Icc (0 : ℝ) 1) (W : WeightData S p P)
    (L : PIdx k) {s i : Fin P.L} (hsi : s ≠ i) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ
      (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
        runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
          (insAt P i (slotOp P (Ref k) (dVA_w S p L θ) 0 i)) (basisInput S false)) = 0 := by
  have hA := boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ
  have hB := boxB2_iso S θ
  have hZ0 : SuppLT 0 (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
    suppLT_zero_kron_one P (refQubitOp k !![1, 0; 0, -1])
  have hl₂ : InsLocal P (insAt P i (slotOp P (Ref k) (dVA_w S p L θ)
      (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) i)) :=
    insLocal_insAt P (keepsBlank_slotOp P (dVA_w S p L θ)
      (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) i)
  rcases lt_or_gt_of_ne hsi with hlt | hlt
  · -- `s < i`: insertion at `i` is last
    cases hpat : P.pattern i
    · have hE := phase_derivW_centeredIns (S := S) (p := p) P L hpat θ
      have hX : SuppLT (i : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) :=
        (hZ0.mono (Nat.zero_le _)).mul ((phase_suppLE_BW W L s).mono (Nat.succ_le_of_lt hlt))
      simpa only [WeightData.vFirst, ← runWith_none] using
        insertion_last P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB hE hX
          (ins₁ := fun _ => none) (fun _ _ => rfl) (insAt_self P i _)
          (fun j hj => insAt_of_ne P (ne_of_gt hj) _) hl₂ (basisInput S false) (basisInput S false)
    · rw [slotOp_eq_zero_of_true P (dVA_w S p L θ) hpat, runWith_insAt_zero,
        Matrix.mulVec_zero, dotProduct_zero]
  · -- `i < s`: test at `s` is last
    have hX : SuppLE (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) :=
      (hZ0.mono (Nat.zero_le _)).mul (phase_suppLE_BW W L s)
    have hc : CenteredTest P (boxA2 S p 0 0 0 θ) (boxB2 S θ) s
        (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) :=
      (phase_BW_centeredTest W L s θ).mul_left (hZ0.mono (Nat.zero_le _))
    simpa only [WeightData.vFirst, ← runWith_none] using
      test_last P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB hX hc
        (ins₁ := fun _ => none) (fun _ _ => rfl)
        (fun j hj => insAt_of_ne P (ne_of_gt (lt_of_lt_of_le hlt hj)) _)
        hl₂ (basisInput S false) (basisInput S false)

/-- Reducing the `W`-variation circuit term to the diagonal `s = i` sum over `A`-slots. -/
theorem phase_circuit_eq_diag (hp : p ∈ Set.Icc (0 : ℝ) 1) (W : WeightData S p P)
    (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ) =
      ∑ s ∈ slotsA P, ∑ L : PIdx k,
        star (W.vFirst θ) ⬝ᵥ
          (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
            runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
              (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false)) := by
  have hdv : ∀ L : PIdx k, W.dvW L θ =
      ∑ i : Fin P.L, runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
        (insAt P i (slotOp P (Ref k) (dVA_w S p L θ) 0 i)) (basisInput S false) := fun _ => rfl
  rw [WeightData.DW, Matrix.mulVec_sum, dotProduct_sum]
  have hL : ∀ L : PIdx k,
      star (W.vFirst θ) ⬝ᵥ
          (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ (lift P (W.BL L) *ᵥ W.dvW L θ)) =
        ∑ s ∈ slotsA P,
          star (W.vFirst θ) ⬝ᵥ
            (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
              runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
                (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false)) := by
    intro L
    rw [outRefOp_refZh'_eq_lift P, Matrix.mulVec_mulVec, ← lift_mul, WeightData.BL,
      Finset.mul_sum, LCBackwardAAux.lift_sum, Matrix.sum_mulVec, dotProduct_sum]
    have hdiag : ∀ s : Fin P.L,
        star (W.vFirst θ) ⬝ᵥ
            (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ W.dvW L θ) =
          star (W.vFirst θ) ⬝ᵥ
            (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
              runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
                (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false)) := by
      intro s
      rw [hdv L, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_eq_single s
        (fun i _ his => phase_distinct hp W L (Ne.symm his) θ)
        (fun hs => absurd (Finset.mem_univ s) hs)
    simp_rw [hdiag]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    simp only [slotsA, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hBW0 : W.BW L s = 0 := by simp [WeightData.BW, hs]
    rw [hBW0, Matrix.mul_zero, lift, Matrix.kronecker_zero, Matrix.zero_mulVec, dotProduct_zero]
  simp_rw [hL]
  exact Finset.sum_comm

end Distinct

/-! ### C42.3–5: Same-slot computation (`phase_same_slot`, FL-20) -/

section SameSlot

variable {k D : ℕ} {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- Coin average C40(a) + sample cancellation on slots `> s` for the coefficient of `W.Tθ`:
`𝒲ᴴ (2 o_s J_s(R)) 𝒲 = compressRefEnvSet (slots < s) (Π^ord_s J_s(R))`. -/
theorem phase_Tθ_coeff_eq_compressRefEnvSet_slotsLT (W : WeightData S p P) (s : Fin P.L) :
    W.compressRefEnv (fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)) =
      W.compressRefEnvSet (phaseSlotsLT P.L s)
        (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r) := by
  have hP_idem : wtOrdProjEnv (L := P.L) (k := k) s * wtOrdProjEnv s = wtOrdProjEnv s := by
    rw [wtOrdProjEnv, ← wtEnvReg_mul, wtOrdProjReg_mul_self]
  have hPJ_comm : ∀ r, Commute (envToRefEnv (wtOrdProjEnv s)) (W.Jref s r) := fun r =>
    LCPhaseAAux.Jref_comm_envToRefEnv_wtOrdProjEnv W s r
  have hPJP : ∀ r, envToRefEnv (wtOrdProjEnv s) * W.Jref s r * envToRefEnv (wtOrdProjEnv s) =
      envToRefEnv (wtOrdProjEnv s) * W.Jref s r := fun r => by
    rw [Matrix.mul_assoc, ← (hPJ_comm r).eq, ← Matrix.mul_assoc, ← envToRefEnv_mul, hP_idem]
  have hoJo : ∀ r, envToRefEnv (W.oEnv s r) * W.Jref s r * envToRefEnv (W.oEnv s r) =
      envToRefEnv (W.oEnv s r) * W.Jref s r := fun r => by
    unfold WeightData.oEnv
    split_ifs
    · exact hPJP r
    · simp
  have h1 : W.compressRefEnv (fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)) =
      W.compressRefEnvSet (Finset.univ.erase s)
        (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r) := by
    rw [show (fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r)) =
        fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r * envToRefEnv (W.oEnv s r))
      from funext fun r => by rw [hoJo r]]
    rw [W.coin_average s (fun r => W.Jref s r)]
    simp_rw [hPJP]
  rw [h1]
  refine W.compressRefEnvSet_eq_of_subset (fun j hj => ?_) _ ?_ ?_
  · simp only [phaseSlotsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ j⟩
  · intro r r' hI _
    have hlt : ∀ j : Fin P.L, (j : ℕ) < s → r j = r' j := fun j hj =>
      hI j (by simp only [phaseSlotsLT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
    simp only [LCPhaseAAux.Jref_past W s hlt]
  · intro r j hjE hjnot M
    have hjs : j ≠ s := (Finset.mem_erase.mp hjE).1
    have hsj : (s : ℕ) < (j : ℕ) := by
      simp only [phaseSlotsLT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
      exact lt_of_le_of_ne hjnot (fun h => hjs (Fin.ext h.symm))
    have hc1 : Commute (envToRefEnv (wtEnvReg j M)) (envToRefEnv (wtOrdProjEnv s)) := by
      show envToRefEnv (wtEnvReg j M) * envToRefEnv (wtOrdProjEnv s) =
        envToRefEnv (wtOrdProjEnv s) * envToRefEnv (wtEnvReg j M)
      rw [← envToRefEnv_mul, ← envToRefEnv_mul, wtOrdProjEnv,
        (wtEnvReg_commute_of_ne hjs M (wtOrdProjReg k)).eq]
    have hc2 : Commute (envToRefEnv (wtEnvReg j M)) (W.Jref s r) :=
      LCPhaseAAux.Jref_comm_envToRefEnv_wtEnvReg_of_gt W hsj r M
    exact hc1.mul_right hc2

/-- **FL-20 same-slot operator identity**: at any `A`-slot `s` and sample record `r`, compressing
the mark-branch `W`-derivative against `N⁻¹ ∑_L x_s J_s(R) Lᵀ_{v_s}` and compressing the
ordinary-branch `Π_0 Z_h` insertion against `Π^ord_s J_s(R)` yield the same operator on
`Omega2 P k`, in the ratio `i p : (1 - p)`. -/
theorem phase_same_slot_compress (hp : p ∈ Set.Icc (0 : ℝ) 1) (W : WeightData S p P)
    {s : Fin P.L} (hs : P.pattern s = false) (r : Fin P.L → W.Sm) (θ : Theta2 k) :
    ((1 - p : ℝ) : ℂ) •
        (∑ L : PIdx k, (4 ^ k : ℂ)⁻¹ •
          ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
            liftRun P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
              (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) *
            slotOp P (Ref k) (dVA_w S p L θ) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) s)) =
      (Complex.I * (p : ℂ)) •
        ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
          liftRun P (envToRefEnv (wtOrdProjEnv (L := P.L) (k := k) s) * W.Jref s r) *
          (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
            liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) := by
  have h2k_ne : (2 * (2 ^ k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k two_ne_zero)
  have h4k_ne : (4 ^ k : ℂ) ≠ 0 := pow_ne_zero k (by norm_num)
  ext ω₁ ω₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hR := LCPhaseAux.slotOp_adj_liftRun_slotOp_liftData_apply hs
    (boxA2 S p 0 0 0 θ) (boxA2 S p 0 0 0 θ) (boxB2 S θ) (boxB2 S θ)
    (envToRefEnv (wtOrdProjEnv (L := P.L) (k := k) s) * W.Jref s r)
    (S.pathProj .zero * S.Zh) ω₁ ω₂
  have hL : ∀ L : PIdx k,
      ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
        liftRun P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
          (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) *
        slotOp P (Ref k) (dVA_w S p L θ) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) s) ω₁ ω₂ =
      if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.2 s = none ∧ ω₂.2.2 s = none then
        ∑ l : Lab2 k, ∑ l' : Lab2 k,
          (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
            (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)
            (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l'))) *
          ((TC.krausOf (boxA2 S p 0 0 0 θ) l)ᴴ * TC.krausOf (dVA_w S p L θ) l') ω₁.1.1 ω₂.1.1
      else 0 := fun L => by
    have h := LCPhaseAux.slotOp_adj_liftRun_slotOp_liftData_apply hs
      (boxA2 S p 0 0 0 θ) (dVA_w S p L θ) (boxB2 S θ) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ)
      (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) 1 ω₁ ω₂
    simpa only [liftData_one, Matrix.mul_one] using h
  simp_rw [hL, hR]
  split_ifs with hcond
  · let core : ℂ := ∑ u : TC.Dat k, ∑ u' : TC.Dat k,
      W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
        (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
      (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1
    have hLHS_L : ∀ L : PIdx k,
        ∑ l : Lab2 k, ∑ l' : Lab2 k,
          (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
            (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)
            (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l'))) *
          ((TC.krausOf (boxA2 S p 0 0 0 θ) l)ᴴ * TC.krausOf (dVA_w S p L θ) l') ω₁.1.1 ω₂.1.1 =
        (Complex.I * (p : ℂ)) * core := by
      intro L
      simp_rw [LCPhaseAux.test_mark_slot_apply W s r (pauli L)ᵀ,
        LCPhaseAux.krausOf_boxA2_tau_zero, LCPhaseAux.krausOf_dVA_w]
      rw [Lab2.sum_univ]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
          ∑ l' : Lab2 k,
            (match Lab2.mark f u v, l' with
              | .mark f u v, .mark f' u' v' =>
                if f = f' then
                  (flowSign f : ℂ) * (pauli L)ᵀ v v' *
                    W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                else 0
              | _, _ => 0) *
            ((branchA2 S p θ (.mark f u v))ᴴ *
              (if l'.isMark then rotGen S .bot (gate2 θ.W) (pauli L) * branchA2 S p θ l'
                else 0)) ω₁.1.1 ω₂.1.1 =
          ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
            ((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I *
              ((pauli L)ᵀ v v' * pauli L v v')) *
              (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
              (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) := by
        intro f u v
        rw [Lab2.sum_univ]
        simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single f]
        · refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
          simp only [↓reduceIte, Lab2.isMark, LCPhaseAux.branchA2_mark_adj_mul_rotGen_mark,
            Matrix.smul_apply, smul_eq_mul, LCPhaseAux.star_amp2_mul_amp2,
            LCPhaseAux.star_ofReal_sqrt_mul_self hp.1]
          have hfs : (flowSign f : ℂ) * (flowSign f : ℂ) = 1 := by
            exact_mod_cast flowSign_mul_self f
          calc (flowSign f : ℂ) * (pauli L)ᵀ v v' *
                  W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                    (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                  ((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I * (flowSign f : ℂ) * pauli L v v' *
                    (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1)
              = ((flowSign f : ℂ) * (flowSign f : ℂ)) *
                  (((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I * ((pauli L)ᵀ v v' * pauli L v v')) *
                    (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                    (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1)) := by
                  ring
            _ = _ := by rw [hfs, one_mul]
        · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf']
        · intro hh; exact absurd (Finset.mem_univ _) hh
      calc ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              ∑ l' : Lab2 k,
                (match Lab2.mark f u v, l' with
                  | .mark f u v, .mark f' u' v' =>
                    if f = f' then
                      (flowSign f : ℂ) * (pauli L)ᵀ v v' *
                        W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                          (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                    else 0
                  | _, _ => 0) *
                ((branchA2 S p θ (.mark f u v))ᴴ *
                  (if l'.isMark then rotGen S .bot (gate2 θ.W) (pauli L) * branchA2 S p θ l'
                    else 0)) ω₁.1.1 ω₂.1.1
          = ∑ _f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              ((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I * ((pauli L)ᵀ v v' * pauli L v v')) *
                (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) :=
            Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => hterm f u v
        _ = (2 : ℂ) * ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              ((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I * ((pauli L)ᵀ v v' * pauli L v v')) *
                (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
              smul_eq_mul]; rfl
        _ = (2 : ℂ) * ((2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) * Complex.I *
              (∑ v : TC.Dat k, ∑ v' : TC.Dat k, (pauli L)ᵀ v v' * pauli L v v')) * core := by
            simp only [core, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            calc ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k, _
                = ∑ u' : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, _ := Finset.sum_comm
              _ = ∑ u' : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, _ :=
                  Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
                    Finset.sum_congr rfl fun v' _ => by ring
        _ = (Complex.I * (p : ℂ)) * core := by
            rw [LCPhaseAux.trace_pauli_mul_self_dat L]
            congr 1; field_simp [h2k_ne]
    have hRHS_eq :
        ∑ l : Lab2 k, ∑ l' : Lab2 k,
          (envToRefEnv (wtOrdProjEnv (L := P.L) (k := k) s) * W.Jref s r)
            (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l)))
            (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l'))) *
          ((TC.krausOf (boxA2 S p 0 0 0 θ) l)ᴴ *
            (TC.krausOf (boxA2 S p 0 0 0 θ) l' * (S.pathProj .zero * S.Zh))) ω₁.1.1 ω₂.1.1 =
        ((1 - p : ℝ) : ℂ) * core := by
      simp_rw [LCPhaseAux.test_ord_slot_apply W s r, LCPhaseAux.krausOf_boxA2_tau_zero]
      rw [Lab2.sum_univ]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
          ∑ l' : Lab2 k,
            (match Lab2.ord f u v, l' with
              | .ord f u v, .ord f' u' v' =>
                if f = f' ∧ v = v' then
                  W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                    (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                else 0
              | _, _ => 0) *
            ((branchA2 S p θ (.ord f u v))ᴴ *
              (branchA2 S p θ l' * (S.pathProj .zero * S.Zh))) ω₁.1.1 ω₂.1.1 =
          ∑ u' : TC.Dat k,
            ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) *
              (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
              (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) := by
        intro f u v
        rw [Lab2.sum_univ]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single f]
        · refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.sum_eq_single v]
          · simp only [and_self, ↓reduceIte, LCPhaseAux.branchA2_ord_adj_mul_ord_path0_Zh,
              Matrix.smul_apply, smul_eq_mul, LCPhaseAux.star_amp2_mul_amp2,
              LCPhaseAux.star_ofReal_sqrt_mul_self (sub_nonneg.mpr hp.2)]
            ring
          · intro v' _ hv'; simp [Ne.symm hv']
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf']
        · intro hh; exact absurd (Finset.mem_univ _) hh
      calc ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              ∑ l' : Lab2 k,
                (match Lab2.ord f u v, l' with
                  | .ord f u v, .ord f' u' v' =>
                    if f = f' ∧ v = v' then
                      W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                        (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0))))
                    else 0
                  | _, _ => 0) *
                ((branchA2 S p θ (.ord f u v))ᴴ *
                  (branchA2 S p θ l' * (S.pathProj .zero * S.Zh))) ω₁.1.1 ω₂.1.1
          = ∑ _f : Fin 2, ∑ u : TC.Dat k, ∑ _v : TC.Dat k, ∑ u' : TC.Dat k,
              ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) *
                (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) :=
            Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => hterm f u v
        _ = (2 : ℂ) * ∑ u : TC.Dat k, ∑ _v : TC.Dat k, ∑ u' : TC.Dat k,
              ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) *
                (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
              smul_eq_mul, Nat.cast_ofNat]
        _ = (2 : ℂ) * ((2 ^ k : ℂ) * ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) * core) := by
            congr 1
            have hv_sum : ∀ u : TC.Dat k,
                ∑ _v : TC.Dat k, ∑ u' : TC.Dat k,
                  ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) *
                    (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                    (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) =
                (2 ^ k : ℂ) * ∑ u' : TC.Dat k,
                  ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) *
                    (W.Jref s r (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord 0 u 0))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord 0 u' 0)))) *
                    (S.pathProj .zero * S.Zh * S.dataOp (Matrix.single u u' 1)) ω₁.1.1 ω₂.1.1) := by
              intro u
              rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ,
                smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            simp_rw [hv_sum, ← Finset.mul_sum]
            dsimp only [core]; ring
        _ = ((1 - p : ℝ) : ℂ) * core := by
            calc (2 : ℂ) * ((2 ^ k : ℂ) * ((2 * (2 ^ k : ℂ))⁻¹ * ((1 - p : ℝ) : ℂ)) * core)
                = (2 * (2 ^ k : ℂ) * (2 * (2 ^ k : ℂ))⁻¹) * (((1 - p : ℝ) : ℂ) * core) := by ring
              _ = ((1 - p : ℝ) : ℂ) * core := by rw [mul_inv_cancel₀ h2k_ne, one_mul]
    simp_rw [hLHS_L, hRHS_eq]
    rw [Finset.sum_const, Finset.card_univ,
      show Fintype.card (PIdx k) = 4 ^ k from by
        change Fintype.card (Bits k × Bits k) = 4 ^ k
        rw [Fintype.card_prod, card_bits, ← mul_pow]; norm_num,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h4k_ne]
  · simp

/-- **C42.3–5 (denominator-free form, valid for all `p ∈ [0, 1]`)**:
`(1 - p) ⟨v_first(θ) | Z_{h'} 𝒟_W v_first(θ)⟩ = i p T(θ)`. -/
theorem phase_same_slot_mul (hp : p ∈ Set.Icc (0 : ℝ) 1) (W : WeightData S p P) (θ : Theta2 k) :
    ((1 - p : ℝ) : ℂ) *
        (star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ)) =
      Complex.I * (p : ℂ) * W.Tθ θ := by
  have hA := boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ
  have hB := boxB2_iso S θ
  have hZ0 : SuppLT 0 (refEnvZh' P k (Lab2 k) (Lab2 k)) :=
    suppLT_zero_kron_one P (refQubitOp k !![1, 0; 0, -1])
  rw [phase_circuit_eq_diag hp W θ, WeightData.Tθ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  let F : Finset (Fin P.L → W.Sm) :=
    Finset.univ.filter fun r : Fin P.L → W.Sm => ∀ j ∉ phaseSlotsLT P.L s, r j = W.tails
  let hvec : Omega2 P k → ℂ :=
    history P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (basisInput S false) (s : ℕ)
  have hZ0s : SuppLT (s : ℕ) (refEnvZh' P k (Lab2 k) (Lab2 k)) := hZ0.mono (Nat.zero_le _)
  have hZ0_comm_samp : ∀ r : Fin P.L → W.Sm,
      Commute (refEnvZh' P k (Lab2 k) (Lab2 k))
        (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) := fun r => by
    show (refQubitOp k !![1, 0; 0, -1] ⊗ₖ (1 : CMatrix (Env2 P.L k))) *
        ((1 : CMatrix (Ref k)) ⊗ₖ W.sampEnvSet (phaseSlotsLT P.L s) r) =
      ((1 : CMatrix (Ref k)) ⊗ₖ W.sampEnvSet (phaseSlotsLT P.L s) r) *
        (refQubitOp k !![1, 0; 0, -1] ⊗ₖ (1 : CMatrix (Env2 P.L k)))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hZ0_comm_samp_adj : ∀ r : Fin P.L → W.Sm,
      Commute (refEnvZh' P k (Lab2 k) (Lab2 k))
        (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ := fun r => by
    rw [envToRefEnv_conjTranspose]
    show (refQubitOp k !![1, 0; 0, -1] ⊗ₖ (1 : CMatrix (Env2 P.L k))) *
        ((1 : CMatrix (Ref k)) ⊗ₖ (W.sampEnvSet (phaseSlotsLT P.L s) r)ᴴ) =
      ((1 : CMatrix (Ref k)) ⊗ₖ (W.sampEnvSet (phaseSlotsLT P.L s) r)ᴴ) *
        (refQubitOp k !![1, 0; 0, -1] ⊗ₖ (1 : CMatrix (Env2 P.L k)))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hLHS_s :
      ((1 - p : ℝ) : ℂ) * ∑ L : PIdx k,
        star (W.vFirst θ) ⬝ᵥ
          (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
            runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
              (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false)) =
      ∑ r ∈ F,
        star (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec) ⬝ᵥ
          ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k)) *
            (((1 - p : ℝ) : ℂ) • ∑ L : PIdx k, (4 ^ k : ℂ)⁻¹ •
              ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
                liftRun P (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
                  (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) *
                slotOp P (Ref k) (dVA_w S p L θ) 0 s))) *ᵥ
          (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec)) := by
    have hLterm : ∀ L : PIdx k,
        star (W.vFirst θ) ⬝ᵥ
          (lift P (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) *ᵥ
            runWith P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
              (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false)) =
        ∑ r ∈ F,
          star (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec) ⬝ᵥ
            ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k)) *
              ((4 ^ k : ℂ)⁻¹ •
                ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
                  liftRun P (envToRefEnv (wtMarkSignEnv s) * W.Jref s r *
                    (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ) *
                  slotOp P (Ref k) (dVA_w S p L θ) 0 s))) *ᵥ
            (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec)) := by
      intro L
      have hsupp : SuppLT ((s : ℕ) + 1) (refEnvZh' P k (Lab2 k) (Lab2 k) * W.BW L s) :=
        (hZ0.mono (Nat.zero_le _)).mul (phase_suppLE_BW W L s)
      have hloc : InsLocal P (insAt P s (slotOp P (Ref k) (dVA_w S p L θ)
          (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) s)) :=
        insLocal_insAt P (keepsBlank_slotOp P (dVA_w S p L θ) 0 s)
      have hcb := cancel_backwards P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB hsupp
        (ins₁ := fun _ => none)
        (ins₂ := insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s))
        (fun _ _ => rfl)
        (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _) hloc
        (basisInput S false) (basisInput S false)
      rw [WeightData.vFirst, ← runWith_none, hcb,
        runHist_succ P _ _ _ _ s.isLt, runHist_succ P _ _ _ _ s.isLt,
        insOps_of_eq_none P _ _ rfl, insOps_of_eq_some P _ _ (insAt_self P s _),
        show runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (fun _ => none) (basisInput S false) s = hvec
          from rfl,
        show runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
            (insAt P s (slotOp P (Ref k) (dVA_w S p L θ) 0 s)) (basisInput S false) s = hvec by
          rw [runHist_congr P _ _ _ (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)]
          rfl,
        LCPhaseAux.dotProduct_midOp_liftRun_midOp ⟨(s : ℕ), s.isLt⟩,
        LCPhaseAux.dotProduct_slotOp_liftRun,
        Fin.eta,
        phase_BW_eq_compressRefEnvSet_slotsLT W L hsA]
      rw [WeightData.compressRefEnvSet, Finset.mul_sum, LCPhaseAux.liftRun_sum,
        Finset.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsr : SuppLT (s : ℕ) (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) :=
        LCPhaseAAux.suppLT_envToRefEnv_sampEnvSet W (fun j hj => (Finset.mem_filter.mp hj).2) r
      set K := liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))
      set Z := liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k))
      set S₀ := slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s
      set S' := slotOp P (Ref k) (dVA_w S p L θ) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) s
      set X := liftRun P (envToRefEnv (wtMarkSignEnv (L := P.L) (k := k) s) * W.Jref s r *
        (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli L)ᵀ)
      have hS0Z : S₀ᴴ * Z = Z * S₀ᴴ :=
        slotOp_conjTranspose_mul_liftRun P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hZ0s le_rfl
      have hS0K : S₀ᴴ * Kᴴ = Kᴴ * S₀ᴴ := by
        rw [show Kᴴ = liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ from
          liftRun_conjTranspose P _]
        exact slotOp_conjTranspose_mul_liftRun P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
          hsr.conjTranspose le_rfl
      have hKS' : K * S' = S' * K :=
        liftRun_mul_slotOp P (dVA_w S p L θ) (0 : Matrix (Fin D × Lab2 k) (Fin D) ℂ) hsr le_rfl
      have hZK : Z * Kᴴ = Kᴴ * Z := by
        rw [show Kᴴ = liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ from
          liftRun_conjTranspose P _, ← liftRun_mul, ← liftRun_mul, (hZ0_comm_samp_adj r).eq]
      rw [liftRun_mul, liftRun_mul, liftRun_mul, ← liftRun_conjTranspose, liftRun_smul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      have hmat : S₀ᴴ * (Z * (Kᴴ * X * K)) * S' = Kᴴ * (Z * (S₀ᴴ * X * S')) * K := by
        calc S₀ᴴ * (Z * (Kᴴ * X * K)) * S'
            = (S₀ᴴ * Z) * Kᴴ * X * (K * S') := by simp only [Matrix.mul_assoc]
          _ = Z * (S₀ᴴ * Kᴴ) * X * (S' * K) := by
              rw [hS0Z, hKS']; simp only [Matrix.mul_assoc]
          _ = (Z * Kᴴ) * (S₀ᴴ * X * S') * K := by
              rw [hS0K]; simp only [Matrix.mul_assoc]
          _ = Kᴴ * (Z * (S₀ᴴ * X * S')) * K := by
              rw [hZK]; simp only [Matrix.mul_assoc]
      rw [hmat]
      exact LCPhaseAux.dotProduct_conj_mul_smul (4 ^ k : ℂ)⁻¹ K (Z * (S₀ᴴ * X * S')) hvec
    simp_rw [hLterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← Finset.mul_sum,
      ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← Matrix.mul_smul]
  have hRHS_s :
      Complex.I * (p : ℂ) *
        (star (W.vFirst θ) ⬝ᵥ
          ((outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *
            lift P (W.compressRefEnv fun r => (2 : ℂ) • (envToRefEnv (W.oEnv s r) * W.Jref s r))) *ᵥ
            W.chiVec s θ)) =
      ∑ r ∈ F,
        star (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec) ⬝ᵥ
          ((liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k)) *
            ((Complex.I * (p : ℂ)) •
              ((slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s)ᴴ *
                liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r) *
                (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
                  liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))))) *ᵥ
          (liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) *ᵥ hvec)) := by
    rw [outRefOp_refZh'_eq_lift P, ← lift_mul, phase_Tθ_coeff_eq_compressRefEnvSet_slotsLT W s]
    have hsupp : SuppLT ((s : ℕ) + 1) (refEnvZh' P k (Lab2 k) (Lab2 k) *
        W.compressRefEnvSet (phaseSlotsLT P.L s)
          (fun r => envToRefEnv (wtOrdProjEnv s) * W.Jref s r)) :=
      (hZ0.mono (Nat.zero_le _)).mul
        (W.suppLE_compressRefEnvSet s (fun j hj => (Finset.mem_filter.mp hj).2.le) _
          fun r => (LCPhaseAAux.suppLE_envToRefEnv_wtEnvReg s _).mul
            (LCPhaseAAux.suppLE_Jref W s r))
    have hloc : InsLocal P (insAt P s (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh))) :=
      insLocal_insAt P (LCPhaseAux.keepsBlank_slotOp_mul_liftData' _ _ s _)
    have hcb := cancel_backwards P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hA hB hsupp
      (ins₁ := fun _ => none)
      (ins₂ := insAt P s (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
        liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)))
      (fun _ _ => rfl)
      (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _) hloc
      (basisInput S false) (basisInput S false)
    rw [WeightData.vFirst, WeightData.chiVec, ← runWith_none, hcb,
      runHist_succ P _ _ _ _ s.isLt, runHist_succ P _ _ _ _ s.isLt,
      insOps_of_eq_none P _ _ rfl, insOps_of_eq_some P _ _ (insAt_self P s _),
      show runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (fun _ => none) (basisInput S false) s = hvec
        from rfl,
      show runHist P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
          (insAt P s (slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s *
            liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)))
          (basisInput S false) s = hvec by
        rw [runHist_congr P _ _ _ (fun j hj => insAt_of_ne P (fun h => by subst h; omega) _)]
        rfl,
      LCPhaseAux.dotProduct_midOp_liftRun_midOp ⟨(s : ℕ), s.isLt⟩,
      LCPhaseAux.dotProduct_slotOp_liftRun,
      Fin.eta]
    rw [WeightData.compressRefEnvSet, Finset.mul_sum, LCPhaseAux.liftRun_sum,
      Finset.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsr : SuppLT (s : ℕ) (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r)) :=
      LCPhaseAAux.suppLT_envToRefEnv_sampEnvSet W (fun j hj => (Finset.mem_filter.mp hj).2) r
    set K := liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))
    set Z := liftRun P (refEnvZh' P k (Lab2 k) (Lab2 k))
    set S₀ := slotOp P (Ref k) (boxA2 S p 0 0 0 θ) (boxB2 S θ) s
    set G := liftData P (Ref k) (Lab2 k) (Lab2 k) (S.pathProj .zero * S.Zh)
    set X := liftRun P (envToRefEnv (wtOrdProjEnv s) * W.Jref s r)
    have hS0Z : S₀ᴴ * Z = Z * S₀ᴴ :=
      slotOp_conjTranspose_mul_liftRun P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hZ0s le_rfl
    have hS0K : S₀ᴴ * Kᴴ = Kᴴ * S₀ᴴ := by
      rw [show Kᴴ = liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ from
        liftRun_conjTranspose P _]
      exact slotOp_conjTranspose_mul_liftRun P (boxA2 S p 0 0 0 θ) (boxB2 S θ)
        hsr.conjTranspose le_rfl
    have hKS0 : K * S₀ = S₀ * K :=
      liftRun_mul_slotOp P (boxA2 S p 0 0 0 θ) (boxB2 S θ) hsr le_rfl
    have hKG : K * G = G * K := (liftData_mul_liftRun P (S.pathProj .zero * S.Zh) _).symm
    have hZK : Z * Kᴴ = Kᴴ * Z := by
      rw [show Kᴴ = liftRun P (envToRefEnv (W.sampEnvSet (phaseSlotsLT P.L s) r))ᴴ from
        liftRun_conjTranspose P _, ← liftRun_mul, ← liftRun_mul, (hZ0_comm_samp_adj r).eq]
    rw [liftRun_mul, liftRun_mul, liftRun_mul, ← liftRun_conjTranspose]
    have hmat : S₀ᴴ * (Z * (Kᴴ * X * K)) * (S₀ * G) =
        Kᴴ * (Z * (S₀ᴴ * X * (S₀ * G))) * K := by
      calc S₀ᴴ * (Z * (Kᴴ * X * K)) * (S₀ * G)
          = (S₀ᴴ * Z) * Kᴴ * X * ((K * S₀) * G) := by simp only [Matrix.mul_assoc]
        _ = Z * (S₀ᴴ * Kᴴ) * X * (S₀ * (K * G)) := by
            rw [hS0Z, hKS0]; simp only [Matrix.mul_assoc]
        _ = (Z * Kᴴ) * (S₀ᴴ * X * (S₀ * G)) * K := by
            rw [hS0K, hKG]; simp only [Matrix.mul_assoc]
        _ = Kᴴ * (Z * (S₀ᴴ * X * (S₀ * G))) * K := by
            rw [hZK]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_smul, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hmat]
    exact LCPhaseAux.dotProduct_conj_mul_smul (Complex.I * (p : ℂ)) K
      (Z * (S₀ᴴ * X * (S₀ * G))) hvec
  rw [hLHS_s, hRHS_s]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [phase_same_slot_compress hp W hsA r θ]

/-- **C42.3–5 (`phase_same_slot`, FL-20)**: for `0 ≤ p < 1`,
`⟨v_first(θ) | Z_{h'} 𝒟_W v_first(θ)⟩ = i (p / (1 - p)) T(θ)`. -/
theorem phase_same_slot (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) (θ : Theta2 k) :
    star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.Tθ θ := by
  have h1p : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
  have hmul := phase_same_slot_mul ⟨hp0, hp1.le⟩ W θ
  apply mul_left_cancel₀ h1p
  rw [hmul, Complex.ofReal_div]
  field_simp [h1p]

/-- Integrated circuit term of the `W`-variation: `E ⟨v_first | Z_{h'} 𝒟_W v_first⟩ =
i (p / (1 - p)) E T`. -/
theorem phase_circuit_integral (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) :
    ∫ θ, star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ)
        ∂(haar2 k) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.ET := by
  have hfun : ∀ θ,
      star (W.vFirst θ) ⬝ᵥ (outRefOp P (Lab2 k) (Lab2 k) (refZh' k D) *ᵥ W.DW θ) =
        (Complex.I * ((p / (1 - p) : ℝ) : ℂ)) * W.Tθ θ := fun θ =>
    phase_same_slot hp0 hp1 W θ
  simp_rw [hfun]
  rw [MeasureTheory.integral_const_mul]
  rfl

end SameSlot

/-! ### C42 (`eq:phase`, LApp `[H20]`) -/

section PhaseBound

variable {k D : ℕ} [NeZero D] {S : TC.Sectors k D} {p : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- **C42 (`eq:phase`, absolute-value form)**: for `0 ≤ p < 1` and `P.ErrLE ε`,
`|a_* - (p / (1 - p)) Re E T| ≤ 2 √ε W.normW`. -/
theorem phase_abs (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) {ε : ℝ} (hP : P.ErrLE ε) :
    |W.aStar - (p / (1 - p)) * W.ET.re| ≤ 2 * Real.sqrt ε * W.normW := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  have hminus : ∀ θ,
      ∑ ω, ‖((phaseResponseSetting W).Pminus *ᵥ (phaseResponseSetting W).w θ) ω‖ ^ 2 ≤ ε :=
    fun θ => minus_part_le S hP false
      (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ) (boxB2_iso S θ)
      (wtCorr S false θ) (phaseCorr_mem_unitaryGroup S θ) (phaseCorr_ideal_parity S hp θ)
  have hresp := (phaseResponseSetting W).response_bound hminus
  have hμ : (phaseResponseSetting W).μ = haar2 k := rfl
  have hDv : (phaseResponseSetting W).Dv = W.DW := rfl
  have hSig : (phaseResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) :=
    phaseResponseSetting_Sig W
  have hM : ∀ θ, (phaseResponseSetting W).Mtest θ = W.MW := phaseResponseSetting_Mtest W
  simp only [hμ, hDv, phaseResponseSetting_v, phaseResponseSetting_w, hSig, hM] at hresp
  have hcirc : ∫ θ, star (W.vFirst θ) ⬝ᵥ
      ((phaseResponseSetting W).Zh' *ᵥ W.DW θ) ∂(haar2 k) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.ET :=
    phase_circuit_integral hp0 hp1 W
  rw [hcirc, phase_output_integral W] at hresp
  have hdiff : Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.ET - Complex.I * (W.aStar : ℂ) =
      Complex.I * (((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)) := by
    ring
  rw [hdiff, norm_mul, Complex.norm_I, one_mul, add_comm (L2 (haar2 k) W.DW)] at hresp
  have hre : ((((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)).re) =
      (p / (1 - p)) * W.ET.re - W.aStar := by
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]
  calc |W.aStar - (p / (1 - p)) * W.ET.re|
      = |(p / (1 - p)) * W.ET.re - W.aStar| := abs_sub_comm _ _
    _ = |(((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)).re| := by rw [hre]
    _ ≤ ‖((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * Real.sqrt ε * W.normW := hresp

/-- **C42 (`eq:phase`, LApp `[H20]`)**: for `0 ≤ p < 1`, `P.ErrLE ε`, `W.normW ≤ C √(p b)`, and
`p / 2 ≤ W.aStar`,
`p / 2 - 2 C √(p b ε) ≤ (p / (1 - p)) Re E T`. -/
theorem phase (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) {ε C b : ℝ} (hP : P.ErrLE ε)
    (hW : W.normW ≤ C * Real.sqrt (p * b)) (hA : p / 2 ≤ W.aStar) :
    p / 2 - 2 * C * Real.sqrt (p * b * ε) ≤ (p / (1 - p)) * W.ET.re := by
  have hε : 0 ≤ ε := hP.nonneg
  have habs := phase_abs hp0 hp1 W hP
  have hsub : W.aStar - (p / (1 - p)) * W.ET.re ≤ 2 * Real.sqrt ε * W.normW :=
    (le_abs_self _).trans habs
  have hbound : 2 * Real.sqrt ε * W.normW ≤ 2 * C * Real.sqrt (p * b * ε) := by
    calc 2 * Real.sqrt ε * W.normW
        ≤ 2 * Real.sqrt ε * (C * Real.sqrt (p * b)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 * C * (Real.sqrt (p * b) * Real.sqrt ε) := by ring
      _ = 2 * C * Real.sqrt (p * b * ε) := by rw [← Real.sqrt_mul' (p * b) hε]
  linarith

/-- **C42 (`eq:phase`, solved for `Re E T`, for `TCRegimeHigh` / `TC.HighParams.h34_arith`)**:
for `0 < p < 1`, `0 ≤ b`, `P.ErrLE ε`, `W.normW ≤ C √(p b)`, and `p / 2 ≤ W.aStar`,
`(1 - p) (1 / 2 - 2 C √(b ε / p)) ≤ Re E T`. -/
theorem phase_re_ET (hp0 : 0 < p) (hp1 : p < 1) (W : WeightData S p P) {ε C b : ℝ}
    (hb : 0 ≤ b) (hP : P.ErrLE ε) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hA : p / 2 ≤ W.aStar) :
    (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) ≤ W.ET.re := by
  have hε : 0 ≤ ε := hP.nonneg
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hph := phase hp0.le hp1 W hP hW hA
  have hmul : ((1 - p) / p) * (p / 2 - 2 * C * Real.sqrt (p * b * ε)) ≤
      ((1 - p) / p) * ((p / (1 - p)) * W.ET.re) :=
    mul_le_mul_of_nonneg_left hph (div_nonneg h1p.le hp0.le)
  have hrhs : ((1 - p) / p) * ((p / (1 - p)) * W.ET.re) = W.ET.re := by
    field_simp [hp0.ne', h1p.ne']
  have hsqrt : Real.sqrt (p * b * ε) / p = Real.sqrt (b * ε / p) := by
    have hpbe : 0 ≤ p * b * ε := mul_nonneg (mul_nonneg hp0.le hb) hε
    calc Real.sqrt (p * b * ε) / p
        = Real.sqrt (p * b * ε) / Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq hp0.le]
      _ = Real.sqrt (p * b * ε / p ^ 2) := (Real.sqrt_div hpbe (p ^ 2)).symm
      _ = Real.sqrt (b * ε / p) := by congr 1; field_simp [hp0.ne']
  have hlhs : ((1 - p) / p) * (p / 2 - 2 * C * Real.sqrt (p * b * ε)) =
      (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) := by
    rw [← hsqrt]
    field_simp [hp0.ne']
  linarith

/-- **C42 (`eq:phase`, absolute-value form, family-local)**: for `0 ≤ p < 1` and
`TC.ErrLEOnFam2Zero P S p ε`, `|a_* - (p / (1 - p)) Re E T| ≤ 2 √ε W.normW`. -/
theorem phase_abs_of_error (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) {ε : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) :
    |W.aStar - (p / (1 - p)) * W.ET.re| ≤ 2 * Real.sqrt ε * W.normW := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  have hminus : ∀ θ,
      ∑ ω, ‖((phaseResponseSetting W).Pminus *ᵥ (phaseResponseSetting W).w θ) ω‖ ^ 2 ≤ ε :=
    fun θ => minus_part_le_of_error S false
      (boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0 0 θ) (boxB2_iso S θ)
      (hP hp θ)
      (wtCorr S false θ) (phaseCorr_mem_unitaryGroup S θ) (phaseCorr_ideal_parity S hp θ)
  have hresp := (phaseResponseSetting W).response_bound hminus
  have hμ : (phaseResponseSetting W).μ = haar2 k := rfl
  have hDv : (phaseResponseSetting W).Dv = W.DW := rfl
  have hSig : (phaseResponseSetting W).Sig = outRefOp P (Lab2 k) (Lab2 k) (parityZ S) :=
    phaseResponseSetting_Sig W
  have hM : ∀ θ, (phaseResponseSetting W).Mtest θ = W.MW := phaseResponseSetting_Mtest W
  simp only [hμ, hDv, phaseResponseSetting_v, phaseResponseSetting_w, hSig, hM] at hresp
  have hcirc : ∫ θ, star (W.vFirst θ) ⬝ᵥ
      ((phaseResponseSetting W).Zh' *ᵥ W.DW θ) ∂(haar2 k) =
      Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.ET :=
    phase_circuit_integral hp0 hp1 W
  rw [hcirc, phase_output_integral W] at hresp
  have hdiff : Complex.I * ((p / (1 - p) : ℝ) : ℂ) * W.ET - Complex.I * (W.aStar : ℂ) =
      Complex.I * (((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)) := by
    ring
  rw [hdiff, norm_mul, Complex.norm_I, one_mul, add_comm (L2 (haar2 k) W.DW)] at hresp
  have hre : ((((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)).re) =
      (p / (1 - p)) * W.ET.re - W.aStar := by
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]
  calc |W.aStar - (p / (1 - p)) * W.ET.re|
      = |(p / (1 - p)) * W.ET.re - W.aStar| := abs_sub_comm _ _
    _ = |(((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)).re| := by rw [hre]
    _ ≤ ‖((p / (1 - p) : ℝ) : ℂ) * W.ET - (W.aStar : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * Real.sqrt ε * W.normW := hresp

/-- **C42 (`eq:phase`, LApp `[H20]`, family-local)**: for `0 ≤ p < 1`,
`TC.ErrLEOnFam2Zero P S p ε`, `W.normW ≤ C √(p b)`, and `p / 2 ≤ W.aStar`,
`p / 2 - 2 C √(p b ε) ≤ (p / (1 - p)) Re E T`. -/
theorem phase_of_error (hp0 : 0 ≤ p) (hp1 : p < 1) (W : WeightData S p P) {ε C b : ℝ}
    (hP : TC.ErrLEOnFam2Zero P S p ε) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hA : p / 2 ≤ W.aStar) :
    p / 2 - 2 * C * Real.sqrt (p * b * ε) ≤ (p / (1 - p)) * W.ET.re := by
  have hε : 0 ≤ ε := hP.nonneg ⟨hp0, hp1.le⟩
  have habs := phase_abs_of_error hp0 hp1 W hP
  have hsub : W.aStar - (p / (1 - p)) * W.ET.re ≤ 2 * Real.sqrt ε * W.normW :=
    (le_abs_self _).trans habs
  have hbound : 2 * Real.sqrt ε * W.normW ≤ 2 * C * Real.sqrt (p * b * ε) := by
    calc 2 * Real.sqrt ε * W.normW
        ≤ 2 * Real.sqrt ε * (C * Real.sqrt (p * b)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 * C * (Real.sqrt (p * b) * Real.sqrt ε) := by ring
      _ = 2 * C * Real.sqrt (p * b * ε) := by rw [← Real.sqrt_mul' (p * b) hε]
  linarith

/-- **C42 (`eq:phase`, solved for `Re E T`, family-local)**:
for `0 < p < 1`, `0 ≤ b`, `TC.ErrLEOnFam2Zero P S p ε`, `W.normW ≤ C √(p b)`, and
`p / 2 ≤ W.aStar`, `(1 - p) (1 / 2 - 2 C √(b ε / p)) ≤ Re E T`. -/
theorem phase_re_ET_of_error (hp0 : 0 < p) (hp1 : p < 1) (W : WeightData S p P) {ε C b : ℝ}
    (hb : 0 ≤ b) (hP : TC.ErrLEOnFam2Zero P S p ε) (hW : W.normW ≤ C * Real.sqrt (p * b))
    (hA : p / 2 ≤ W.aStar) :
    (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) ≤ W.ET.re := by
  have hε : 0 ≤ ε := hP.nonneg ⟨hp0.le, hp1.le⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hph := phase_of_error hp0.le hp1 W hP hW hA
  have hmul : ((1 - p) / p) * (p / 2 - 2 * C * Real.sqrt (p * b * ε)) ≤
      ((1 - p) / p) * ((p / (1 - p)) * W.ET.re) :=
    mul_le_mul_of_nonneg_left hph (div_nonneg h1p.le hp0.le)
  have hrhs : ((1 - p) / p) * ((p / (1 - p)) * W.ET.re) = W.ET.re := by
    field_simp [hp0.ne', h1p.ne']
  have hsqrt : Real.sqrt (p * b * ε) / p = Real.sqrt (b * ε / p) := by
    have hpbe : 0 ≤ p * b * ε := mul_nonneg (mul_nonneg hp0.le hb) hε
    calc Real.sqrt (p * b * ε) / p
        = Real.sqrt (p * b * ε) / Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq hp0.le]
      _ = Real.sqrt (p * b * ε / p ^ 2) := (Real.sqrt_div hpbe (p ^ 2)).symm
      _ = Real.sqrt (b * ε / p) := by congr 1; field_simp [hp0.ne']
  have hlhs : ((1 - p) / p) * (p / 2 - 2 * C * Real.sqrt (p * b * ε)) =
      (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) := by
    rw [← hsqrt]
    field_simp [hp0.ne']
  linarith

end PhaseBound

end

end Indefinite.LC
