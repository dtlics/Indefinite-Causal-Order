import Indefinite.UBPortDecoder
import Indefinite.UBSchur

/-!
# The Bell-pair program of the `A` side (`UBBellProgram`)

Upper-bound track, wave 2.  Both batches of calls to `A` in the three-batch circuit use port
programs made of independent Bell pairs (`σ_m = 1/d^m`).  This module specializes the port data of
`UBPortProgram` to Bell pairs and proves the facts about its Gram operator that Lemma 11
(`UBCrossing`) uses: the decomposition `G = ∑_s G_s` with `G_s = (d/k)|Ω⟩⟨Ω|_{𝒯ℐ_s}`, the moments
`G_s² = (d²/k) G_s`, `E G_s = 1/k`, `E (G_s G_{s'}) = 1/k²` (`s ≠ s'`) and
`E (G − 1)² = ((d² − 1)/k)·1`, the invariance of `G` and `√G` under `U ⊗ Ū^{⊗k}`, and the scalar
`γ`: `T† √G T = E √G = γ·1` with `0 ≤ γ ≤ 1` and `1 − γ ≤ (d² − 1)/(2k)`.

**Plan.**  Tier C outline, Part 5.5, row `UBBellProgram` ("Bell-pair A program;
`T†√G T` is scalar"; imports `UBPortDecoder`, `UBSchur`) and Part 3.6 (Lemma 11).  Source plan
upper-bound outline, §5.2, module 9 (`bellData`, `bell_gram`, `Gs_sq`, `expect_Gs_mul`,
`expect_gram_sub_one_sq`, `bell_gram_invariant`, `expect_sqrt_scalar`, `one_sub_gamma_le`), with
D5 and D8 of §1.1, L7 of §2.1 and steps (i)–(ii) of Lemma 11 in §2.2 (FLAG-11: the proof gives
`1 − γ² ≤ (d² − 1)/m`, slightly stronger than the paper's `1 − γ² ≤ a_A`).  The master plan's
optional HM route (R31) is not used: no `HM*` module is imported.

**Paper.**  Section 4.1 (`sections/ports.tex`, `sec:late-input`): for independent Bell pairs
`G_C = (d²/k) ∑_s Φ_{target, I_s}`, each retained half is maximally mixed, and
`E_C (G_C − I)² = (d² − 1) I/k`, which bounds the late-input loss through
`(√G_C − I)² ⪯ (G_C − I)²`.  Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): both
batches of `A` use Bell pairs, `σ_m = I/d^m`; in the proof of Lemma 11 (`lem:upper-crossing`),
`G = ∑_s G_s` with `G_s = (d/m)|Ω⟩⟨Ω|_{target, I_s}`, `T† √G T` is scalar by unitary invariance,
and `G_s² = a_A G_s` with the factorization of distinct terms under the expectation gives
`1 − γ² ≤ 2(1 − γ) ≤ ‖T†(G − I)² T‖ = (d² − 1)/m`.

## Conventions

* `k = k' + 1 ≥ 1` ports and `d ≥ 1` (`[NeZero d]`: for `d = 0` there is no port data, since
  `Tr σ_k = 0`).  In `UBCrossing` the `A` program has `m = m' + 1` ports and `a_A = d²/m`.
* `bellScale d n = d^{-n/2} = (√d)^{-n}`.  The Bell data `bellData d k'` has `rt = d^{-k/2}·1`,
  `irt = d^{k/2}·1` and `rt' = d^{-(k−1)/2}·1`, so `σ_k = d^{-k}·1` (`bellData_sigma`) and
  `σ_{k−1} = d^{-(k−1)}·1` (`bellData_sigma'`).
* `G_s = Gs d k' s = (d/k) • omegaSlot s 1`, where `omegaSlot s 1 = |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ 1` with the
  unnormalized `|Ω⟩ = ∑_i |i, i⟩` (`UBPortProgram`); `UBBellProgramAux.omegaSlot_eq_reindex`
  writes it with `UBSchur.omegaOp` and `UBProdOp.regSlotEquiv`.
* The partial expectation `E = (bellData d k').expect` is `ptExp σ_k` of `UBSchur`
  (`UBBellProgramAux.expect_eq_ptExp`, the plan's `expect_eq`, by `rfl`), and for Bell pairs it
  is the normalized partial trace `d^{-k} Tr_ℐ` (`bell_expect_apply`).
* `γ = bellGamma d k' = Re Tr(E √G)/d` is a real number; real scalars are written
  `((x : ℝ) : ℂ) • 1`, as in `UBSchur.ptExp_eq_ofReal_smul_one_of_tpow`.
* For `UBCrossing`: with `T = (bellData d m').progT A` and `J = ((√G ⊗ 1_𝒪) ⊗ 1_ℰ) T`, Lemma 11 (i)
  `J† T = γ·1` is `progT_sqrtGram_scalar` (`√G` is Hermitian), and (ii) uses
  `one_sub_gamma_sq_le`.  The entry formulas `bell_retrieval_apply`, `bell_junkVec_apply`,
  `bell_progT_apply` and `bell_expect_apply` are the Bell inputs of the computation in
  Lemma 11 (iii) (`‖W† z‖² ≤ (d²/m)‖z‖²` for `z ⊥ ran V`).

## Contents

* scales: `bellScale`, `bellScale_sq`, `bellScale_mul_sqrt_pow`, `sqrt_pow_mul_bellScale`,
  `bellScale_mul_sqrt_pow_succ`;
* `bellData` (UB L7, D8) with `bellData_rt`, `bellData_irt`, `bellData_rt'`, `bellData_sigma`,
  `bellData_sigma'`; entries `bell_progCalls`, `bell_progT_apply`, `bell_retrieval_apply`,
  `bell_junkVec_apply`, `bell_expect_apply`;
* the Gram operator (UB L7.1–L7.4): `Gs`, `Gs_apply`, `bell_gram`, `Gs_sq`, `expect_Gs`,
  `expect_Gs_sq`, `expect_Gs_mul`, `expect_gram_sq`, `expect_gram_sub_one_sq`;
* invariance (UB 2.2 (i) step 2): `Gs_invariant`, `bell_gram_invariant`,
  `bell_sqrtGram_invariant`, `bell_sigma_commute_tpow`;
* the scalar `γ` (Lemma 11 (i), (ii)): `bellGamma`, `bell_expect_sqrtGram`, `bellGamma_nonneg`,
  `bellGamma_le_one`, `expect_sqrt_scalar`, `bellGamma_eq_of_expect`, `one_sub_gamma_le`,
  `one_sub_gamma_sq_le`, and
  "`T† √G T` is scalar": `progHat_sqrtGram_scalar`, `progT_sqrtGram_scalar`;
* helpers `UBBellProgramAux.bellScale_smul_one_mul_self`,
  `UBBellProgramAux.trace_inv_pow_smul_one`, `UBBellProgramAux.expect_eq_ptExp`,
  `UBBellProgramAux.expect_sum`, `UBBellProgramAux.omegaSlot_eq_reindex`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### The scale `d^{-n/2}` -/

/-- The scale `d^{-n/2} = (√d)^{-n}` of a Bell program on `n` ports (UB L7). -/
def bellScale (d n : ℕ) : ℝ :=
  (Real.sqrt d ^ n)⁻¹

/-- `(d^{-n/2})² = d^{-n}`. -/
theorem bellScale_sq (d n : ℕ) : bellScale d n ^ 2 = ((d : ℝ) ^ n)⁻¹ := by
  rw [bellScale, inv_pow, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- `d^{-n/2} d^{n/2} = 1`. -/
theorem bellScale_mul_sqrt_pow (d n : ℕ) [NeZero d] : bellScale d n * Real.sqrt d ^ n = 1 :=
  inv_mul_cancel₀ (pow_ne_zero n (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos d))))

/-- `d^{n/2} d^{-n/2} = 1`. -/
theorem sqrt_pow_mul_bellScale (d n : ℕ) [NeZero d] : Real.sqrt d ^ n * bellScale d n = 1 :=
  mul_inv_cancel₀ (pow_ne_zero n (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos d))))

/-- `d^{-(k−1)/2} d^{k/2} = √d`: the factor of the Bell retrieval map
`R = (d/√k) ⊕_s ⟨Φ_d|_{𝒯ℐ_s} = (√d/√k) ⊕_s ⟨Ω|_{𝒯ℐ_s}`. -/
theorem bellScale_mul_sqrt_pow_succ (d n : ℕ) [NeZero d] :
    bellScale d n * Real.sqrt d ^ (n + 1) = Real.sqrt d := by
  rw [pow_succ, ← mul_assoc, bellScale_mul_sqrt_pow, one_mul]

namespace UBBellProgramAux

/-- `(d^{-n/2}·1)(d^{-n/2}·1) = d^{-n}·1` on `n` registers. -/
theorem bellScale_smul_one_mul_self (d n : ℕ) :
    (((bellScale d n : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) *
        (((bellScale d n : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) =
      ((d : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, ← sq,
    bellScale_sq]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- `Tr (d^{-n}·1) = 1` on `n` registers. -/
theorem trace_inv_pow_smul_one (d n : ℕ) [NeZero d] :
    (((d : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)).trace = 1 := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, Nat.cast_pow]
  exact inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 (NeZero.ne d)))

end UBBellProgramAux

/-! ### The Bell port data (UB L7, D8) -/

/-- **UB L7, D8, the Bell program** on `k = k' + 1` ports ("both batches use Bell pairs, so
`σ_m = I/d^m`"): `rt = σ_k^{1/2} = d^{-k/2}·1`, `irt = σ_k^{-1/2} = d^{k/2}·1` and
`rt' = σ_{k−1}^{1/2} = d^{-(k−1)/2}·1`.  It needs `d ≥ 1` (`Tr σ_k = 1`). -/
def bellData (d k' : ℕ) [NeZero d] : PortData d k' where
  rt := ((bellScale d (k' + 1) : ℝ) : ℂ) • 1
  irt := ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) • 1
  rt' := ((bellScale d k' : ℝ) : ℂ) • 1
  rt_herm := isHermitian_one.smul (Complex.conj_ofReal (bellScale d (k' + 1)))
  irt_herm := isHermitian_one.smul (Complex.conj_ofReal (Real.sqrt d ^ (k' + 1)))
  rt'_herm := isHermitian_one.smul (Complex.conj_ofReal (bellScale d k'))
  irt_rt := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      sqrt_pow_mul_bellScale, Complex.ofReal_one, one_smul]
  rt_irt := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      bellScale_mul_sqrt_pow, Complex.ofReal_one, one_smul]
  tr := by
    rw [UBBellProgramAux.bellScale_smul_one_mul_self, UBBellProgramAux.trace_inv_pow_smul_one]
  tr' := by
    rw [UBBellProgramAux.bellScale_smul_one_mul_self, UBBellProgramAux.trace_inv_pow_smul_one]

/-- **UB L7.1, the Bell Gram summand** `G_s = (d/k)|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ 1` on the target and the
`k = k' + 1` retained halves (`omegaSlot` of `UBPortProgram`, unnormalized `|Ω⟩`); the Bell Gram
operator is `G = ∑_s G_s` (`bell_gram`). -/
def Gs (d k' : ℕ) (s : Fin (k' + 1)) :
    Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ :=
  ((d : ℂ) / ((k' : ℂ) + 1)) • omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ)

/-- **Lemma 11 (i), the scalar `γ`**: `γ = Re Tr(E √G)/d`, so that `E √G = T† √G T = γ·1`
(`bell_expect_sqrtGram`, `progT_sqrtGram_scalar`), with `0 ≤ γ ≤ 1`. -/
def bellGamma (d k' : ℕ) [NeZero d] : ℝ :=
  ((bellData d k').expect (bellData d k').sqrtGram).trace.re / d

/-! ### Results that hold for every `d` -/

section Generic

variable {d k' : ℕ}

/-- The program after the calls for a scalar program `c·1` on `n` ports:
`progCalls (c·1) C x o e = c · (⊗_s C_{e s}) o x`. -/
theorem bell_progCalls {n : ℕ} {I : Type*} (c : ℂ) (C : I → Matrix (Fin d) (Fin d) ℂ)
    (x o : Fin n → Fin d) (e : Fin n → I) :
    progCalls (c • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) C x o e =
      c * prodOp (fun s => C (e s)) o x := by
  simp only [progCalls, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- `G_s` entrywise: `G_s ((t, x), (t₂, x₂)) = (d/k) δ_{t, x s} δ_{t₂, x₂ s} δ_{x_ŝ, x₂_ŝ}`. -/
theorem Gs_apply (s : Fin (k' + 1)) (t : Fin d) (x : Fin (k' + 1) → Fin d) (t₂ : Fin d)
    (x₂ : Fin (k' + 1) → Fin d) :
    Gs d k' s (t, x) (t₂, x₂) =
      if t = x s ∧ t₂ = x₂ s ∧ s.removeNth x = s.removeNth x₂ then (d : ℂ) / ((k' : ℂ) + 1)
      else 0 := by
  simp only [Gs, Matrix.smul_apply, omegaSlot_apply, Matrix.one_apply, smul_eq_mul, ite_and,
    mul_ite, mul_one, mul_zero]

/-- **UB L7.2** (proof of Lemma 11: "`G_s² = a_A G_s`"): `G_s² = (d²/k) G_s`, since
`⟨Ω|Ω⟩ = d` (`omegaOp_mul_self`). -/
theorem Gs_sq (s : Fin (k' + 1)) :
    Gs d k' s * Gs d k' s = ((d : ℂ) ^ 2 / ((k' : ℂ) + 1)) • Gs d k' s := by
  have hre : omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) =
      Matrix.reindex (regSlotEquiv (Fin d) (Fin d) s) (regSlotEquiv (Fin d) (Fin d) s)
        (omegaOp d ⊗ₖ (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ)) := by
    ext ⟨t, x⟩ ⟨t₂, x₂⟩
    simp only [omegaSlot_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      regSlotEquiv_symm_apply, Matrix.kronecker_apply, omegaOp_apply, ite_mul, one_mul, zero_mul]
  have hsq : omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) *
      omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) =
      (d : ℂ) • omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) := by
    rw [hre]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      omegaOp_mul_self, Matrix.one_mul, Matrix.smul_kronecker]
    rfl
  rw [Gs, Matrix.smul_mul, Matrix.mul_smul, hsq]
  simp only [smul_smul]
  congr 1
  ring

namespace UBBellProgramAux

/-- `|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ` is `|Ω⟩⟨Ω| ⊗ M` (`UBSchur.omegaOp`) with the target and retained half
`s` split off by `regSlotEquiv` (the identity announced in the conventions of `UBPortProgram`). -/
theorem omegaSlot_eq_reindex (s : Fin (k' + 1))
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    omegaSlot s M = Matrix.reindex (regSlotEquiv (Fin d) (Fin d) s)
      (regSlotEquiv (Fin d) (Fin d) s) (omegaOp d ⊗ₖ M) := by
  ext ⟨t, x⟩ ⟨t₂, x₂⟩
  simp only [omegaSlot_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    regSlotEquiv_symm_apply, Matrix.kronecker_apply, omegaOp_apply, ite_mul, one_mul, zero_mul]

/-- **UB A0, the plan's `expect_eq`**: the partial expectation of a port program is `ptExp σ_k`
of `UBSchur` (the same formula). -/
theorem expect_eq_ptExp (P : PortData d k') {α α' : Type*}
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect Y = ptExp P.sigma Y :=
  rfl

/-- The partial expectation commutes with finite sums. -/
theorem expect_sum (P : PortData d k') {α α' ι : Type*} (s : Finset ι)
    (f : ι → Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect (∑ i ∈ s, f i) = ∑ i ∈ s, P.expect (f i) :=
  map_sum (AddMonoidHom.mk'
    (fun Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ => P.expect Y)
    fun Y Y' => P.expect_add Y Y') f s

end UBBellProgramAux

/-- **UB 2.2 (i) step 2, one summand** (G5): `G_s` is invariant under `U ⊗ Ū^{⊗k}` for unitary
`U`, since `(U ⊗ Ū)|Ω⟩⟨Ω|(U ⊗ Ū)† = |Ω⟩⟨Ω|` on the target and half `s`
(`kronecker_conj_omegaOp`, with `tpow_split`, `kronecker_slotKron`,
`UBBellProgramAux.omegaSlot_eq_reindex`) and `Ū^{⊗k'}` is unitary on the other halves. -/
theorem Gs_invariant {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (s : Fin (k' + 1)) :
    (U ⊗ₖ tpow (k' + 1) (U.map star)) * Gs d k' s * (U ⊗ₖ tpow (k' + 1) (U.map star))ᴴ =
      Gs d k' s := by
  rw [Gs, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hW : tpow k' (U.map star) * (tpow k' (U.map star))ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (tpow_mem_unitary (map_star_mem_unitary hU))
  rw [tpow_split (U.map star) s, kronecker_slotKron, UBBellProgramAux.omegaSlot_eq_reindex,
    Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker (U ⊗ₖ U.map star), ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, kronecker_conj_omegaOp hU, Matrix.mul_one, hW]

end Generic

/-! ### The Bell program (`d ≥ 1`) -/

section Bell

variable {d k' : ℕ} [NeZero d]

@[simp] theorem bellData_rt :
    (bellData d k').rt =
      ((bellScale d (k' + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) :=
  rfl

@[simp] theorem bellData_irt :
    (bellData d k').irt =
      ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) :=
  rfl

@[simp] theorem bellData_rt' :
    (bellData d k').rt' =
      ((bellScale d k' : ℝ) : ℂ) • (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :=
  rfl

/-- **UB L7** ("each retained half is maximally mixed"): `σ_k = d^{-k}·1`. -/
@[simp] theorem bellData_sigma :
    (bellData d k').sigma =
      ((d : ℂ) ^ (k' + 1))⁻¹ • (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) :=
  UBBellProgramAux.bellScale_smul_one_mul_self d (k' + 1)

/-- `σ_{k−1} = d^{-(k−1)}·1`. -/
@[simp] theorem bellData_sigma' :
    (bellData d k').sigma' = ((d : ℂ) ^ k')⁻¹ • (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :=
  UBBellProgramAux.bellScale_smul_one_mul_self d k'

/-! #### Entries (the Bell inputs of Lemma 11 (iii)) -/

/-- **UB L7.3**: for Bell pairs the partial expectation is the normalized partial trace,
`E Y = d^{-k} Tr_ℐ Y` ("tracing the unused ports leaves `I/d^{m−1}` on their retained halves"). -/
theorem bell_expect_apply {α α' : Type*}
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) (a' : α') (a : α) :
    (bellData d k').expect Y a' a = ((d : ℂ) ^ (k' + 1))⁻¹ * ∑ x, Y (a', x) (a, x) := by
  rw [PortData.expect_apply, bellData_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.one_apply]

/-- The Bell program after the calls, entrywise:
`T (((t', x), o), e) t = δ_{t' t} d^{-k/2} (⊗_s A_{e s}) o x`. -/
theorem bell_progT_apply {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (t' : Fin d)
    (x o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) (t : Fin d) :
    (bellData d k').progT C (((t', x), o), e) t =
      if t' = t then ((bellScale d (k' + 1) : ℝ) : ℂ) * prodOp (fun s => C (e s)) o x
      else 0 := by
  rw [PortData.progT_apply, bellData_rt, bell_progCalls]

/-- **The Bell retrieval map** (Section 4.1: `R_C = (d/√k) ⊕_s ⟨Φ_d|_{target, I_s}`), entrywise:
`R (t', (s, x', o')) ((t, x), o) = k^{-1/2} √d` if the port `o s` is routed to `t'`
(`o = insertNth s t' o'`) and the target is contracted with half `s` (`x = insertNth s t x'`),
and `0` otherwise. -/
theorem bell_retrieval_apply (t' : Fin d) (s : Fin (k' + 1)) (x' o' : Fin k' → Fin d) (t : Fin d)
    (x o : Fin (k' + 1) → Fin d) :
    (bellData d k').retrieval (t', (s, x', o')) ((t, x), o) =
      if o = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) ∧
          x = (Fin.insertNth s t x' : Fin (k' + 1) → Fin d) then
        portScale k' * ((Real.sqrt d : ℝ) : ℂ)
      else 0 := by
  rw [PortData.retrieval_apply, bellData_rt', bellData_irt]
  have hsum : ∑ y : Fin k' → Fin d,
      (((bellScale d k' : ℝ) : ℂ) • (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ)) x' y *
      (((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) (Fin.insertNth s t y) x =
      if x = (Fin.insertNth s t x' : Fin (k' + 1) → Fin d) then
        ((Real.sqrt d : ℝ) : ℂ)
      else 0 := by
    rw [Fintype.sum_eq_single x']
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.one_apply]
      by_cases hx : x = (Fin.insertNth s t x' : Fin (k' + 1) → Fin d)
      · rw [if_pos hx.symm, if_pos hx, mul_one, ← Complex.ofReal_mul,
          bellScale_mul_sqrt_pow_succ]
      · rw [if_neg (Ne.symm hx), if_neg hx, mul_zero, mul_zero]
    · intro y hy
      simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hy), smul_eq_mul, mul_zero,
        zero_mul]
  rw [hsum]
  by_cases ho : o = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) <;>
    by_cases hx : x = (Fin.insertNth s t x' : Fin (k' + 1) → Fin d) <;>
    simp [ho, hx]

/-- **The Bell junk vector**, entrywise: `λ((s, x', o'), e') = k^{-1/2} d^{-(k−1)/2}
(⊗_r A_{e' r}) o' x'` (the `k − 1` unused Bell pairs after their calls). -/
theorem bell_junkVec_apply {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (s : Fin (k' + 1))
    (x' o' : Fin k' → Fin d) (e : Fin k' → I) :
    (bellData d k').junkVec C (s, x', o') e =
      portScale k' * (((bellScale d k' : ℝ) : ℂ) * prodOp (fun r => C (e r)) o' x') := by
  show portScale k' * progCalls (((bellScale d k' : ℝ) : ℂ) • 1) C x' o' e = _
  rw [bell_progCalls]

/-! #### The Gram operator and its moments (UB L7.1–L7.4) -/

/-- **UB L7.1** (Section 4.1, `G_C = (d²/k) ∑_s Φ_{target, I_s}`): the Bell Gram operator is
`G = ∑_s G_s`, from `irt = d^{k/2}·1`, `σ_{k−1} = d^{-(k−1)}·1` and `omegaSlot_smul`. -/
theorem bell_gram : (bellData d k').gram = ∑ s, Gs d k' s := by
  rw [PortData.gram, bellData_irt, bellData_sigma']
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
      (((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) =
      ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) := by
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have h2 : ∑ s : Fin (k' + 1),
      omegaSlot s (((d : ℂ) ^ k')⁻¹ • (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ)) =
      ((d : ℂ) ^ k')⁻¹ • ∑ s : Fin (k' + 1),
        omegaSlot s (1 : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) := by
    simp only [omegaSlot_smul, ← Finset.smul_sum]
  have hrt : ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) * ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) =
      (d : ℂ) ^ (k' + 1) := by
    rw [← Complex.ofReal_mul, ← sq, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_pow, Complex.ofReal_natCast]
  have hcoeff : ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) * ((Real.sqrt d ^ (k' + 1) : ℝ) : ℂ) *
      ((d : ℂ) ^ k')⁻¹ * ((k' : ℂ) + 1)⁻¹ = (d : ℂ) / ((k' : ℂ) + 1) := by
    rw [hrt, pow_succ, show (d : ℂ) ^ k' * (d : ℂ) * ((d : ℂ) ^ k')⁻¹ * ((k' : ℂ) + 1)⁻¹ =
        ((d : ℂ) ^ k' * ((d : ℂ) ^ k')⁻¹) * ((d : ℂ) / ((k' : ℂ) + 1)) by ring,
      mul_inv_cancel₀ (pow_ne_zero k' (Nat.cast_ne_zero.2 (NeZero.ne d))), one_mul]
  rw [h1, h2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Gs]
  congr 1
  rw [← hcoeff]
  ring

/-- **UB L7.3**: `E G_s = (1/k)·1` (`Tr_{ℐ_s} |Ω⟩⟨Ω| = 1`, normalized by `d^{-1}`). -/
theorem expect_Gs (s : Fin (k' + 1)) :
    (bellData d k').expect (Gs d k' s) = ((k' : ℂ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext t' t
  rw [bell_expect_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Gs_apply, and_true]
  rw [sum_insertNth s]
  simp only [Fin.insertNth_apply_same]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  by_cases h : t' = t
  · subst h
    rw [if_pos rfl, mul_one, Fintype.sum_eq_single t']
    · rw [Finset.sum_congr rfl fun y _ => if_pos ⟨rfl, rfl⟩, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow,
        show ((d : ℂ) ^ (k' + 1))⁻¹ * ((d : ℂ) ^ k' * ((d : ℂ) / ((k' : ℂ) + 1))) =
          (((d : ℂ) ^ (k' + 1))⁻¹ * (d : ℂ) ^ (k' + 1)) * ((k' : ℂ) + 1)⁻¹ by
            rw [pow_succ]; ring,
        inv_mul_cancel₀ (pow_ne_zero _ hd), one_mul]
    · intro a ha
      exact Finset.sum_eq_zero fun y _ => if_neg fun h' => ha h'.1.symm
  · rw [if_neg h, mul_zero]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ =>
      if_neg fun h' => h (h'.1.trans h'.2.symm))

/-- `E G_s² = (d²/k²)·1` (`Gs_sq` and `expect_Gs`). -/
theorem expect_Gs_sq (s : Fin (k' + 1)) :
    (bellData d k').expect (Gs d k' s * Gs d k' s) =
      ((d : ℂ) ^ 2 / ((k' : ℂ) + 1) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Gs_sq, PortData.expect_smul, expect_Gs, smul_smul, ← div_eq_mul_inv, div_div, ← sq]

private theorem removeNth_eq_iff_eq {α : Type*} {s s' : Fin (k' + 1)} (hss' : s ≠ s')
    (x z : Fin (k' + 1) → α) :
    s.removeNth x = s.removeNth z ∧ s'.removeNth z = s'.removeNth x ↔ z = x := by
  constructor
  · rintro ⟨h1, h2⟩
    funext r
    by_cases hrs : r = s
    · subst hrs
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hss'
      have h := congrFun h2 j
      simpa only [Fin.removeNth_apply, hj] using h
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hrs
      have h := congrFun h1 j
      simpa only [Fin.removeNth_apply, hj] using h.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

omit [NeZero d] in
private theorem Gs_mul_Gs_diag_apply {s s' : Fin (k' + 1)} (hss' : s ≠ s') (t' t : Fin d)
    (x : Fin (k' + 1) → Fin d) :
    (Gs d k' s * Gs d k' s') (t', x) (t, x) =
      if t' = t ∧ x s = t' ∧ x s' = t' then
        ((d : ℂ) / ((k' : ℂ) + 1)) * ((d : ℂ) / ((k' : ℂ) + 1))
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ u : Fin d, ∀ z : Fin (k' + 1) → Fin d,
      Gs d k' s (t', x) (u, z) * Gs d k' s' (u, z) (t, x) =
        if u = t' ∧ z = x ∧ t' = t ∧ x s = t' ∧ x s' = t' then
          ((d : ℂ) / ((k' : ℂ) + 1)) * ((d : ℂ) / ((k' : ℂ) + 1))
        else 0 := by
    intro u z
    rw [Gs_apply, Gs_apply]
    by_cases h1 : t' = x s ∧ u = z s ∧ s.removeNth x = s.removeNth z
    · by_cases h2 : u = z s' ∧ t = x s' ∧ s'.removeNth z = s'.removeNth x
      · have hzx : z = x := (removeNth_eq_iff_eq hss' x z).1 ⟨h1.2.2, h2.2.2⟩
        subst hzx
        have hut' : u = t' := h1.2.1.trans h1.1.symm
        have htt' : t' = t := h1.1.trans (h1.2.1.symm.trans (h2.1.trans h2.2.1.symm))
        rw [if_pos h1, if_pos h2,
          if_pos ⟨hut', rfl, htt', h1.1.symm, h2.2.1.symm.trans htt'.symm⟩]
      · rw [if_pos h1, if_neg h2, mul_zero, if_neg]
        rintro ⟨rfl, rfl, rfl, hx1, hx2⟩
        exact h2 ⟨hx2.symm, hx2.symm, rfl⟩
    · rw [if_neg h1, zero_mul, if_neg]
      rintro ⟨rfl, rfl, rfl, hx1, hx2⟩
      exact h1 ⟨hx1.symm, hx1.symm, rfl⟩
  simp only [hterm]
  rw [Fintype.sum_eq_single t']
  · rw [Fintype.sum_eq_single x]
    · by_cases h : t' = t ∧ x s = t' ∧ x s' = t'
      · rw [if_pos ⟨rfl, rfl, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2.2), if_neg h]
    · intro z hz
      exact if_neg fun h' => hz h'.2.1
  · intro u hu
    exact Finset.sum_eq_zero fun z _ => if_neg fun h' => hu h'.1

/-- **UB L7.3** ("distinct terms factor under expectation over the Bell pairs"): for `s ≠ s'`,
`E (G_s G_{s'}) = (1/k²)·1` (teleportation contraction). -/
theorem expect_Gs_mul {s s' : Fin (k' + 1)} (hss' : s ≠ s') :
    (bellData d k').expect (Gs d k' s * Gs d k' s') =
      (((k' : ℂ) + 1) ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  cases k' with
  | zero => exact absurd (Fin.ext (by omega)) hss'
  | succ m =>
    ext t' t
    rw [bell_expect_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Gs_mul_Gs_diag_apply hss']
    by_cases h : t' = t
    · subst h
      rw [if_pos rfl, mul_one]
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hss'.symm
      rw [sum_insertNth s, Fintype.sum_eq_single t']
      · simp only [Fin.insertNth_apply_same, ← hr, Fin.insertNth_apply_succAbove]
        rw [sum_insertNth r, Fintype.sum_eq_single t']
        · simp only [Fin.insertNth_apply_same, and_self, if_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
          rw [show ((d : ℂ) ^ (m + 1 + 1))⁻¹ * ((d : ℂ) ^ m *
                (((d : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) *
                  ((d : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)))) =
                (((d : ℂ) ^ (m + 1 + 1))⁻¹ * (d : ℂ) ^ (m + 1 + 1)) *
                  ((((m + 1 : ℕ) : ℂ) + 1) ^ 2)⁻¹ by
              rw [pow_succ, pow_succ, ← inv_pow]; ring,
            inv_mul_cancel₀ (pow_ne_zero _ hd), one_mul]
        · intro b hb
          exact Finset.sum_eq_zero fun w _ => by
            simp only [Fin.insertNth_apply_same]
            exact if_neg fun h' => hb h'.2.2
      · intro a ha
        exact Finset.sum_eq_zero fun y _ => by
          simp only [Fin.insertNth_apply_same]
          exact if_neg fun h' => ha h'.2.1
    · rw [if_neg h, mul_zero]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => if_neg fun h' => h h'.1)

/-- **UB L7.4, first half**: `E G² = ((d² + k − 1)/k)·1`
(`k (d²/k²) + k(k − 1)/k²`, from `bell_gram`, `expect_Gs_sq`, `expect_Gs_mul`). -/
theorem expect_gram_sq :
    (bellData d k').expect ((bellData d k').gram * (bellData d k').gram) =
      ((((d : ℝ) ^ 2 + k') / ((k' : ℝ) + 1) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [bell_gram, Finset.sum_mul]
  simp only [Finset.mul_sum, UBBellProgramAux.expect_sum]
  have hinner : ∀ s : Fin (k' + 1),
      ∑ s' : Fin (k' + 1), (bellData d k').expect (Gs d k' s * Gs d k' s') =
        (((d : ℂ) ^ 2 + (k' : ℂ)) / ((k' : ℂ) + 1) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), expect_Gs_sq]
    have herase : ∑ s' ∈ Finset.univ.erase s, (bellData d k').expect (Gs d k' s * Gs d k' s') =
        ((k' : ℂ) / ((k' : ℂ) + 1) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Finset.sum_congr rfl fun s' hs' =>
          expect_Gs_mul (Finset.ne_of_mem_erase hs').symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv]
    rw [herase, ← add_smul]
    congr 1
    ring
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hk : ((k' : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k'
  push_cast
  rw [sq ((k' : ℂ) + 1), div_mul_eq_div_div,
    show ((k' : ℂ) + 1) * (((d : ℂ) ^ 2 + (k' : ℂ)) / ((k' : ℂ) + 1) / ((k' : ℂ) + 1)) =
      (((k' : ℂ) + 1) * ((k' : ℂ) + 1)⁻¹) * (((d : ℂ) ^ 2 + (k' : ℂ)) / ((k' : ℂ) + 1)) by ring,
    mul_inv_cancel₀ hk, one_mul]

/-- **UB L7.4** (Section 4.1: "`E_C (G_C − I)² = (d² − 1) I/k`"):
`E (G − 1)² = ((d² − 1)/k)·1` (`expect_gram_sq`, `E G = 1`, `E 1 = 1`). -/
theorem expect_gram_sub_one_sq :
    (bellData d k').expect (((bellData d k').gram - 1) ^ 2) =
      ((((d : ℝ) ^ 2 - 1) / ((k' : ℝ) + 1) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    PortData.expect_sub, expect_gram_sq, PortData.expect_gram, PortData.expect_one, sub_self,
    sub_zero]
  rw [show ((((d : ℝ) ^ 2 + k') / ((k' : ℝ) + 1) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 1 =
      ((((((d : ℝ) ^ 2 + k') / ((k' : ℝ) + 1)) - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Fin d) (Fin d) ℂ) by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]]
  congr 2
  have hk : ((k' : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((d : ℝ) ^ 2 + (k' : ℝ)) / ((k' : ℝ) + 1) - 1 =
      ((d : ℝ) ^ 2 + (k' : ℝ)) / ((k' : ℝ) + 1) - ((k' : ℝ) + 1) / ((k' : ℝ) + 1) by
    rw [div_self hk]]
  ring

/-! #### Invariance under `U ⊗ Ū^{⊗k}` (UB 2.2 (i) step 2) -/

/-- **UB 2.2 (i) step 2, the plan's `bell_gram_invariant`**: `(U ⊗ Ū^{⊗k}) G (U ⊗ Ū^{⊗k})† = G`
for every unitary `U` (`bell_gram`, `Gs_invariant`). -/
theorem bell_gram_invariant {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ tpow (k' + 1) (U.map star)) * (bellData d k').gram *
        (U ⊗ₖ tpow (k' + 1) (U.map star))ᴴ = (bellData d k').gram := by
  rw [bell_gram, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => Gs_invariant hU s

/-- `√G` is invariant under `U ⊗ Ū^{⊗k}` (G3.5, `TC.cfc_unitary_conj`). -/
theorem bell_sqrtGram_invariant {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    (U ⊗ₖ tpow (k' + 1) (U.map star)) * (bellData d k').sqrtGram *
        (U ⊗ₖ tpow (k' + 1) (U.map star))ᴴ = (bellData d k').sqrtGram := by
  have hW : U ⊗ₖ tpow (k' + 1) (U.map star) ∈
      unitary (Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) :=
    Matrix.kronecker_mem_unitary hU (tpow_mem_unitary (map_star_mem_unitary hU))
  rw [(bellData d k').sqrtGram_eq, ← TC.cfc_unitary_conj hW, bell_gram_invariant hU]

/-- `σ_k = d^{-k}·1` commutes with every tensor power. -/
theorem bell_sigma_commute_tpow (U : Matrix (Fin d) (Fin d) ℂ) :
    Commute (bellData d k').sigma (tpow (k' + 1) U) := by
  rw [bellData_sigma]
  exact (Commute.one_left _).smul_left _

/-! #### The scalar `γ` (Lemma 11 (i), (ii)) -/

/-- **Lemma 11 (i)** ("By unitary invariance `T† √G T` is scalar"; UB 2.2 (i) steps 2–3):
`E √G = γ·1` (`UBSchur.ptExp_eq_ofReal_smul_one_of_tpow` with `bell_sigma_commute_tpow` and
`bell_sqrtGram_invariant`). -/
theorem bell_expect_sqrtGram :
    (bellData d k').expect (bellData d k').sqrtGram =
      ((bellGamma d k' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h := ptExp_eq_ofReal_smul_one_of_tpow (bellData d k').sigma_isHermitian
    (bellData d k').sqrtGram_isHermitian (fun U _ => bell_sigma_commute_tpow U)
    (fun U hU => bell_sqrtGram_invariant hU)
  rw [← trace_ptExp, ← UBBellProgramAux.expect_eq_ptExp] at h
  rw [bellGamma]
  exact h

/-- `γ ≥ 0` (`E √G ⪰ 0`, UB G2). -/
theorem bellGamma_nonneg : 0 ≤ bellGamma d k' :=
  div_nonneg (Complex.nonneg_iff.1 (bellData d k').expect_sqrtGram_posSemidef.trace_nonneg).1
    (Nat.cast_nonneg d)

/-- `γ ≤ 1` (`E √G ⪯ 1`, UB L6). -/
theorem bellGamma_le_one : bellGamma d k' ≤ 1 := by
  have h := (Matrix.le_iff.1 (bellData d k').expect_sqrtGram_le_one).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h
  have h' := (Complex.nonneg_iff.1 h).1
  rw [Complex.sub_re, Complex.natCast_re] at h'
  rw [bellGamma, div_le_one (Nat.cast_pos.2 (NeZero.pos d))]
  linarith

/-- **The plan's `expect_sqrt_scalar`**: `E √G = γ·1` for some `0 ≤ γ ≤ 1` (namely
`γ = bellGamma d k'`). -/
theorem expect_sqrt_scalar :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
      (bellData d k').expect (bellData d k').sqrtGram = (γ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨bellGamma d k', bellGamma_nonneg, bellGamma_le_one, bell_expect_sqrtGram⟩

/-- The scalar of `E √G` is unique (`d ≥ 1`): a `γ` with `E √G = γ·1`, for instance the one of
`expect_sqrt_scalar`, is `bellGamma d k'`. -/
theorem bellGamma_eq_of_expect {γ : ℝ}
    (hγ : (bellData d k').expect (bellData d k').sqrtGram =
      (γ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    γ = bellGamma d k' := by
  have h := congrFun (congrFun (hγ.symm.trans bell_expect_sqrtGram) 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **Lemma 11 (ii), the plan's `one_sub_gamma_le`** (UB 2.2 (ii) step 2):
`1 − γ ≤ (d² − 1)/(2k)`, from `1 − E √G ⪯ ½ E (G − 1)²` (`late_loss_le`, UB L6 and L7.5) and
`expect_gram_sub_one_sq`. -/
theorem one_sub_gamma_le :
    1 - bellGamma d k' ≤ ((d : ℝ) ^ 2 - 1) / (2 * ((k' : ℝ) + 1)) := by
  have hle := (bellData d k').late_loss_le
  rw [bell_expect_sqrtGram, expect_gram_sub_one_sq] at hle
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) - ((bellGamma d k' : ℝ) : ℂ) • 1 =
      (((1 - bellGamma d k' : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have h2 : (1 / 2 : ℂ) • ((((d : ℝ) ^ 2 - 1) / ((k' : ℝ) + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) =
      ((((d : ℝ) ^ 2 - 1) / (2 * ((k' : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [smul_smul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    congr 2
    rw [div_mul_eq_div_div_swap]
    ring
  rw [h1, h2] at hle
  have h := (Matrix.le_iff.1 hle).trace_nonneg
  rw [← sub_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
  have h' := (Complex.nonneg_iff.1 h).1
  rw [Complex.ofReal_re] at h'
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  nlinarith

/-- **Lemma 11 (ii)** (FLAG-11): `1 − γ² ≤ 2(1 − γ) ≤ (d² − 1)/k`. -/
theorem one_sub_gamma_sq_le :
    1 - bellGamma d k' ^ 2 ≤ ((d : ℝ) ^ 2 - 1) / ((k' : ℝ) + 1) := by
  have h := one_sub_gamma_le (d := d) (k' := k')
  rw [div_mul_eq_div_div_swap] at h
  nlinarith [sq_nonneg (1 - bellGamma d k')]

/-- **"`T̂† √G T̂` is scalar"** (before the calls): `T̂† (√G ⊗ 1_𝒪) T̂ = γ·1`. -/
theorem progHat_sqrtGram_scalar :
    (bellData d k').progHatᴴ *
        ((bellData d k').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) *
        (bellData d k').progHat =
      ((bellGamma d k' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [(bellData d k').progHat_expect, bell_expect_sqrtGram]

/-- **"`T† √G T` is scalar"** (master plan row `UBBellProgram`; Lemma 11 (i) `J† T = γ·1` with
`J = ((√G ⊗ 1_𝒪) ⊗ 1_ℰ) T`): for every complete Kraus family `C`,
`T_C† ((√G ⊗ 1_𝒪) ⊗ 1_ℰ) T_C = γ·1` (A0, `progT_expect`). -/
theorem progT_sqrtGram_scalar {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    ((bellData d k').progT C)ᴴ *
        (((bellData d k').sqrtGram ⊗ₖ
            (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) *
        (bellData d k').progT C =
      ((bellGamma d k' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [(bellData d k').progT_expect hC, bell_expect_sqrtGram]

end Bell

end

end Indefinite.UB
