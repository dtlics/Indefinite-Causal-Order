import Indefinite.V2HaarAlignOperator
import Indefinite.V2HaarUnequalDefs

/-!
# The short-list inverse in the unequal-budget appendix

The protocol names the long marked box A and the short unmarked box B.
Thus the short list in these coordinates consists of the slots with pattern
value true. On this list only the input filter changes. The output filter
still uses all earlier sampled outputs, with the same conjugation rule.
-/

set_option autoImplicit false
open scoped Matrix ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp.Haar.Unequal

open LC Weights

noncomputable section

variable {k L D : ℕ}

section Pointwise

variable (pat : Fin L → Bool) (θ a : ℝ) (b : Fin L → Bool) (x : Draws k L)

theorem mem_priorInputs (i : Fin L) (q : TC.Addr L) :
    q ∈ priorInputs pat b i ↔
      ∃ j : Fin L, (pat j = true ∧ b j = false) ∧ j < i ∧ TC.Addr.slotIn j = q := by
  rw [priorInputs, mem_priorRegs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem slotIn_mem_priorInputs (i j : Fin L) :
    TC.Addr.slotIn j ∈ priorInputs pat b i ↔ (pat j = true ∧ b j = false) ∧ j < i := by
  simp [mem_priorInputs]

theorem slotIn_notMem_priorInputs (i : Fin L) :
    TC.Addr.slotIn i ∉ priorInputs pat b i := by
  simp [slotIn_mem_priorInputs]

theorem priorInputs_past (i : Fin L) {b' : Fin L → Bool}
    (hb : ∀ j : Fin L, j < i → b j = b' j) :
    priorInputs pat b i = priorInputs pat b' i := by
  ext q
  rw [mem_priorInputs, mem_priorInputs]
  constructor
  · rintro ⟨j, ⟨hp, h⟩, hlt, rfl⟩
    exact ⟨j, ⟨hp, (hb j hlt).symm.trans h⟩, hlt, rfl⟩
  · rintro ⟨j, ⟨hp, h⟩, hlt, rfl⟩
    exact ⟨j, ⟨hp, (hb j hlt).trans h⟩, hlt, rfl⟩

/-- The two input factors and the common output factor are determined by
the earlier mask and the earlier sampled directions alone. -/
theorem weights_past (i : Fin L) {b' : Fin L → Bool} {x' : Draws k L}
    (hb : ∀ j : Fin L, j < i → b j = b' j)
    (hx : ∀ j : Fin L, j < i → b j = true → ∀ d, x (j, d) = x' (j, d)) :
    let z := weights pat θ b (inputs pat a b x)
    let z' := weights pat θ b' (inputs pat a b' x')
    z.1 i = z'.1 i ∧ z.2.1 i = z'.2.1 i ∧ z.2.2.1 i = z'.2.2.1 i := by
  obtain ⟨hu, hc, hr⟩ := Haar.weights_past pat a b x i hb hx
  simp only [weights, Haar.weights, inputs, hu, hc, hr, priorInputs_past pat b i hb,
    and_self]

/-- The longer list retains exactly the sampled inverse and the scalar normalizer. -/
theorem long_factors {i : Fin L} (hi : pat i = false) :
    let z := weights pat θ b (inputs pat a b x)
    z.1 i = (wtEnvRegs L k).op1 (.slotIn i) (uFilt pat a b x i) ∧
    z.2.1 i = (normU pat a b x i : ℂ) • (1 : CMatrix (Env2 L k)) := by
  simp only [weights, hi, ↓reduceIte, Haar.weights, inputs, and_self]

/-- At the shorter box, the input inverse is the partial transpose of
the Bell resolvent with its center relabeled to the current input.
Its normalizer acts on the previous wires and contains no measured vector. -/
theorem short_factors (y : Inputs k L) {i : Fin L} (hi : pat i = true) :
    let z := weights pat θ b y
    let ℛ := wtEnvRegs L k
    let Y := TC.Addr.slotIn i
    let C := z.1 i
    C = ℛ.ptAt Y (1 + (θ : ℂ) • ∑ q ∈ priorInputs pat b i, ℛ.bellAt Y q)⁻¹ ∧
    z.2.1 i = (1 - (4 ^ k : ℂ)⁻¹) •
      ((ℛ.avAt Y C) ^ 2 - (4 ^ k : ℂ)⁻¹ • ℛ.avAt Y (C ^ 2))⁻¹ := by
  simp only [weights, hi, Bool.true_eq_false, ↓reduceIte, transNormalizer, transDenom,
    transferWeight, bellResolvent, Ssum, and_self]

/-- The transferred normalizer belongs to the permutation algebra of the
partner registers. It commutes with the weight and every current input operator. -/
theorem short_commutation (y : Inputs k L) {i : Fin L} (hi : pat i = true) :
    let z := weights pat θ b y
    let ℛ := wtEnvRegs L k
    let Y := TC.Addr.slotIn i
    let C := z.1 i
    let c := z.2.1 i
    c ∈ permSpan ℛ (priorInputs pat b i) ∧ Commute c C ∧
      (∀ M, Commute c (ℛ.op1 Y M)) ∧
      Commute C (ℛ.avAt Y C) ∧ Commute C (ℛ.avAt Y (C ^ 2)) := by
  have hY := slotIn_notMem_priorInputs pat b i
  simp only [weights, hi, Bool.true_eq_false, ↓reduceIte]
  exact ⟨transNormalizer_mem _ hY θ, transNormalizer_commute_weight _ hY θ,
    transNormalizer_commute_op1 _ hY θ, weight_commute_avg _ hY θ⟩

/-- The same Bell sandwich results whether the inverse is placed on
the reference or transferred to the current short-list input. -/
theorem short_bell_transfer (y : Inputs k L) {i : Fin L} (hi : pat i = true)
    (hθ : 0 ≤ θ) :
    let ℛ := wtRefEnvRegs L k
    let K := bellResolvent ℛ .ref (priorInputs pat b i) θ
    let C := envToRefEnv ((weights pat θ b y).1 i)
    let Φ := ℛ.bellAt .ref (.slotIn i)
    K * Φ * K = C * Φ * C := by
  have hh := (LAppLemma10Aux.envToRefEnv_trans_parts (k := k) (Y := .slotIn i)
    (Q := priorInputs pat b i) ⟨i, Or.inl rfl⟩
    (fun q hq => by
      obtain ⟨j, _, _, rfl⟩ := (mem_priorInputs pat b i q).mp hq
      exact ⟨j, Or.inl rfl⟩) θ).1
  simp only [weights, hi, Bool.true_eq_false, ↓reduceIte, hh]
  exact bell_weight_transfer _ hθ (by simp [mem_priorInputs])
    (slotIn_notMem_priorInputs pat b i) (by simp)

theorem long_opU {i : Fin L} (hi : pat i = false) (M : CMatrix (TC.Dat k)) :
    opU (weights pat θ b (inputs pat a b x)) i M =
      opU (Haar.weights b (inputs pat a b x)) i M := by
  simp only [opU, weights, hi, ↓reduceIte]

theorem short_opU (y : Inputs k L) {i : Fin L} (hi : pat i = true)
    (M : CMatrix (TC.Dat k)) :
    opU (weights pat θ b y) i M =
      transU (wtEnvRegs L k) (.slotIn i) (priorInputs pat b i) θ M := by
  simp only [opU, weights, hi, Bool.true_eq_false, ↓reduceIte, transU, Matrix.mul_assoc]

/-- Both boxes use the same pooled, trace-normalized output. -/
theorem shared_output (s t : Fin L) :
    let z := weights pat θ b (inputs pat a b x)
    z.2.2.1 s = rFilt pat a b x s ∧
    ePair z s t = sampleE (wtEnvRegs L k) (.slotOut s) (.slotOut t)
      (filterInv pat a b x .v s) :=
  ⟨rfl, rfl⟩

theorem opD_calibration (s : Fin L) :
    let z := weights pat θ b (inputs pat a b x)
    (4 ^ k : ℂ)⁻¹ • ∑ M : PIdx k,
      wtAvAt (wtEnvRegs L k) (.slotOut s)
        (opD z s (pauli M) * (wtEnvRegs L k).op1 (.slotOut s) (pauli M)) =
      (wtEnvRegs L k).op1 (.slotOut s) 1 :=
  Haar.opD_calibration pat a b x s

theorem ePair_pauli {s t : Fin L} (hst : s ≠ t) :
    let z := weights pat θ b (inputs pat a b x)
    ePair z s t = (4 ^ k : ℂ)⁻¹ • ∑ M : PIdx k,
      opD z s (pauli M) * (wtEnvRegs L k).op1 (.slotOut t) (pauli M)ᵀ :=
  Haar.ePair_pauli pat a b x hst

end Pointwise

section Expansions

open scoped Kronecker

/-- The reference expansion holds for every operator-valued input
normalizer, including that of the shorter box. -/
theorem jRef_pauli (z : Weights k L) (i : Fin L) :
    jRef z i = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtRefEnvRegs L k).op1 .ref (pauli H) * envToRefEnv (opU z i (pauli H)ᵀ) := by
  have hne : (TC.Addr.ref : TC.Addr L) ≠ .slotIn i := by simp
  rw [jRef, bell_sub_eq_pauli_sum k, TC.Regs.op2_smul, TC.Regs.op2_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← (wtRefEnvRegs L k).op1_mul_op1 hne, wtRefEnvRegs_op1_slotIn,
    ← Matrix.mul_assoc (envToRefEnv (z.2.1 i * z.1 i)),
    ← (wtRefEnvRegs_op1_ref_comm_envToRefEnv (L := L) (k := k)
      (pauli H) (z.2.1 i * z.1 i)).eq]
  simp only [opU, envToRefEnv_mul, Matrix.mul_assoc]

/-- The analogous output expansion uses exactly the same operator-valued input map. -/
theorem jOut_pauli (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (z : Weights k P.L) (i : Fin P.L) :
    jOut P S z i = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtOutRegs P S).op1 .out (pauli H) * lift P (envToRefEnv (opU z i (pauli H)ᵀ)) := by
  have hne : (TC.Addr.out : TC.Addr P.L) ≠ .slotIn i := by simp
  rw [jOut, bell_sub_eq_pauli_sum k, TC.Regs.op2_smul, TC.Regs.op2_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← (wtOutRegs P S).op1_mul_op1 hne, wtOutRegs_op1_of_ne_out P S hne.symm,
    wtRefEnvRegs_op1_slotIn, ← Matrix.mul_assoc (lift P (envToRefEnv (z.2.1 i * z.1 i))),
    ← (wtOutRegs_op1_out_comm_lift P S (pauli H) (envToRefEnv (z.2.1 i * z.1 i))).eq]
  simp only [opU, envToRefEnv_mul, lift_mul, Matrix.mul_assoc]

end Expansions

section Parameters

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (b : Fin P.L → Bool) (x : Draws k P.L)

theorem priorInputs_card_le (i : Fin P.L) : (priorInputs P.pattern b i).card ≤ P.countB := by
  unfold priorInputs
  refine card_priorRegs_le.trans ?_
  exact Finset.card_le_card fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩

theorem priorInputs_scale (hc : P.CountLE HP.m HP.ℓ) (i : Fin P.L) :
    cs.lam / HP.β * (priorInputs P.pattern b i).card ≤ cs.lam * (4 : ℝ) ^ k := by
  have hcard : ((priorInputs P.pattern b i).card : ℝ) ≤ HP.β * 4 ^ k := by
    rw [← HP.hℓ]
    exact_mod_cast (priorInputs_card_le P b i).trans hc.countB_le
  refine (mul_le_mul_of_nonneg_left hcard (div_nonneg cs.lam_pos.le HP.β_pos.le)).trans_eq ?_
  field_simp [HP.β_pos.ne']

theorem short_scale (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8) (i : Fin P.L) :
    0 ≤ cs.lam / HP.β ∧ cs.lam / HP.β ≤ 1 ∧
      cs.lam / HP.β * (priorInputs P.pattern b i).card ≤ 4 ^ k / 8 := by
  refine ⟨div_nonneg cs.lam_pos.le HP.β_pos.le,
    div_le_one_of_le₀ (by linarith [HP.one_le_β]) HP.β_pos.le, ?_⟩
  refine (priorInputs_scale P HP b hc i).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The average is bounded below by 1 − λ, the denominator by 1/2,
and the normalizer is a bounded positive operator. -/
theorem short_bounds (y : Inputs k P.L) {i : Fin P.L} (hi : P.pattern i = true)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8) (hk : 2 ≤ k) :
    let z := weights P.pattern (cs.lam / HP.β) b y
    let ℛ := wtEnvRegs P.L k
    let Y := TC.Addr.slotIn i
    let C := z.1 i
    let c := z.2.1 i
    (0 ≤ C ∧ C ≤ ((1 + cs.lam / HP.β : ℝ) : ℂ) • 1) ∧
    ((1 - cs.lam : ℝ) : ℂ) • 1 ≤ ℛ.avAt Y C ∧
    ((1 / 2 : ℝ) : ℂ) • 1 ≤ (ℛ.avAt Y C) ^ 2 - (4 ^ k : ℂ)⁻¹ • ℛ.avAt Y (C ^ 2) ∧
    (0 ≤ c ∧ c ≤ ((2 : ℝ) : ℂ) • 1) := by
  obtain ⟨h0, h1, hQ⟩ := short_scale P HP b hc hlam i
  have hY := slotIn_notMem_priorInputs P.pattern b i
  simp only [weights, hi, Bool.true_eq_false, ↓reduceIte]
  exact ⟨transfer_bounds _ h0 hY, avg_weight_ge _ h0 hY (priorInputs_scale P HP b hc i),
    half_le_transDenom _ h0 h1 hk hY hQ, transNormalizer_bounds _ h0 h1 hk hY hQ⟩

/-- The manuscript's input calibration holds at every slot. Its proof
uses the scalar normalization on the long list and the operator one on the short list. -/
theorem opU_calibration (i : Fin P.L) (hc : P.CountLE HP.m HP.ℓ)
    (hlam : cs.lam ≤ 1 / 8) (hk : 2 ≤ k) :
    let z := weights P.pattern (cs.lam / HP.β) b (inputs P.pattern HP.a b x)
    let ℛ := wtEnvRegs P.L k
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      wtAvAt ℛ (.slotIn i) (opU z i (pauli H)ᵀ * ℛ.op1 (.slotIn i) (pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 (.slotIn i) 1 := by
  dsimp only
  cases hi : P.pattern i with
  | false =>
    simp_rw [long_opU _ _ _ _ _ hi]
    exact Haar.opU_calibration P.pattern HP.a b x i
  | true =>
    obtain ⟨h0, h1, hQ⟩ := short_scale P HP b hc hlam i
    have hav : ∀ X, wtAvAt (wtEnvRegs P.L k) (.slotIn i) X =
        (wtEnvRegs P.L k).avAt (.slotIn i) X := fun X => by
      rw [wtAvAt, TC.Regs.avAt_apply]
    simp_rw [short_opU _ _ _ _ hi, hav, ← map_sum, ← map_smul]
    exact calib_transU _ h0 h1 hk (slotIn_notMem_priorInputs P.pattern b i) hQ

end Parameters

end

end Indefinite.LApp.Haar.Unequal
