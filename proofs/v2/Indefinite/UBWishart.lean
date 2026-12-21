import Indefinite.UBWishartA
import Indefinite.UBProdOp

/-!
# The middle ensemble `σ_k = E τ^{⊗k}` (`UBWishart`)

Paper: Appendix G (`decoder.tex`).
* §G.1 "Selecting one port coherently": the programs use "permutation-invariant states with
  marginal `σ_{k−1}` on any `k−1` registers and `σ_0 = 1`", and `σ_k` must be full rank.
* §G.2 "Preparing the middle ports" (`sec:ub-ports`): "Choose the density proportional to
  `det(τ)^r` with respect to Hilbert–Schmidt volume on trace-one positive matrices, with `r = 4d`,
  and set `σ_k = E τ^{⊗k}`"; the argument uses "the `U^{⊗N}` symmetry of `σ_N` for every unitary
  `U`".

Plan: upper-bound outline §1.1 D9, §2.3 W3–W4 and §5.2 module 12 (`UBWishart`);
Tier C outline §5.5, row `UBWishart`, and Part 7, P3 (FLAG-3: `σ_k` is defined
entrywise, with complex-valued integrals; neither matrix-valued Bochner integrals nor the law of
`τ` on the trace-one slice are used). The weight, the expectation `wexp`, `τ = tau` and
`Y = Yinv` are in `UBWishartA` (imported here, split off by the size rule of master plan §3.2);
consumers import this file only.

## Contents

* `sigmaW d k : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ`, the state `σ_k` on `k` registers, with
  entries `σ_k(x, y) = E[∏_s τ_{x_s y_s}] = E[(τ^{⊗k})_{xy}]` (`sigmaW_apply`,
  `sigmaW_apply_tpow`); `sigmaW_zero` (`σ_0 = 1`);
* W4.1: `sigmaW_isHermitian`, `trace_sigmaW` (`d ≥ 1`);
* W4.2: `sigmaW_posDef` (`σ_k ≻ 0`, so `psdSqrt`/`psdInvSqrt` apply);
* W4.3: `sigmaW_perm` (permutation invariance);
* W4.4: `sigmaW_marginal` (the slot-`s` marginal of `σ_{k+1}` is `σ_k`; `d ≥ 1`);
* W4.5: `wexp_conj_invariant` (`E[F(U · U†)] = E[F]`), `sigmaW_conj_tpow`
  (`U^{⊗k} σ_k U^{⊗k}† = σ_k`) and `sigmaW_commute_tpow`;
* helpers: `norm_tpow_tau_apply_le` (the entries of `τ^{⊗k}` have modulus at most `1` on the
  cone) and `integrable_weight_mul_tpow` (so `wexp` is additive on them).

Edge cases: `d = 0` is allowed except in `trace_sigmaW` and `sigmaW_marginal`, which are false
for `d = 0` (then `σ_k` is the `0 × 0` matrix for `k ≥ 1`). `k = 0` is allowed everywhere.

Consumers: `UBWishartIBP` (re-exports everything), `UBMiddleProgram` (`middleData` from
`psdSqrt`/`psdInvSqrt` of `sigmaW d (N'+1)` and `sigmaW d N'`), `UBTensorCommute`
(`sigmaW_commute_tpow` with diagonal unitaries, `sigmaW_perm`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Indefinite.UB

noncomputable section

variable {d k : ℕ}

namespace UBWishartAux

/-- Integrability of `w · F` survives multiplying `F` by a constant. -/
theorem integrable_const_mul (c : ℂ) {F : HE d → ℂ}
    (h : Integrable (fun x => weight x • F x)) :
    Integrable (fun x => weight x • (c * F x)) :=
  (h.const_mul c).congr (Filter.Eventually.of_forall fun x => mul_smul_comm (weight x) c (F x))

/-- Linearity of `wexp` on a finite linear combination of `w`-integrable functions. -/
theorem wexp_sum_const_mul {ι : Type*} [Fintype ι] (c : ι → ℂ) (F : ι → HE d → ℂ)
    (hF : ∀ i, Integrable (fun x => weight x • F i x)) :
    wexp (fun x => ∑ i, c i * F i x) = ∑ i, c i * wexp (F i) := by
  rw [wexp_sum (F := fun i x => c i * F i x) Finset.univ
    (fun i _ => integrable_const_mul (c i) (hF i))]
  exact Finset.sum_congr rfl fun i _ => wexp_const_mul (c i) (F i)

/-- The quadratic form `v† M v` as a sum over pairs of indices. -/
theorem dotProduct_mulVec_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = ∑ p : ι × ι, (star (v p.1) * v p.2) * M p.1 p.2 := by
  simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The entries of `A M B` as a sum over pairs of indices. -/
theorem mul_mul_apply_eq_sum {ι : Type*} [Fintype ι] (A M B : Matrix ι ι ℂ) (x y : ι) :
    (A * M * B) x y = ∑ p : ι × ι, (A x p.1 * B p.2 y) * M p.1 p.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end UBWishartAux

/-- **W3/W4: the middle state** `σ_k = E τ^{⊗k}` on `k` registers of dimension `d`, entrywise:
`σ_k(x, y) = E[∏_{s<k} τ_{x_s y_s}]` (FLAG-3). -/
def sigmaW (d k : ℕ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  Matrix.of fun x y => wexp (fun z : HE d => ∏ s, tau z (x s) (y s))

theorem sigmaW_apply (x y : Fin k → Fin d) :
    sigmaW d k x y = wexp (fun z : HE d => ∏ s, tau z (x s) (y s)) :=
  rfl

/-- `σ_k(x, y) = E[(τ^{⊗k})_{xy}]`, with the tensor power `tpow` of `UBProdOp`. -/
theorem sigmaW_apply_tpow (x y : Fin k → Fin d) :
    sigmaW d k x y = wexp (fun z : HE d => tpow k (tau z) x y) :=
  rfl

/-- The entries of `τ^{⊗k}` have modulus at most `1` on the cone (`norm_tau_apply_le`). -/
theorem norm_tpow_tau_apply_le {z : HE d} (hz : z ∈ posCone d) (x y : Fin k → Fin d) :
    ‖tpow k (tau z) x y‖ ≤ 1 := by
  rw [tpow_apply, norm_prod]
  exact Finset.prod_le_one (fun s _ => norm_nonneg _) (fun s _ => norm_tau_apply_le hz _ _)

/-- `w · (τ^{⊗k})_{xy}` is integrable (`integrable_weight_mul_of_le`, with `norm_tpow_tau_apply_le`
and the continuity of `τ` on the cone, `continuousOn_tau`). Hence `wexp` is additive on such
entries (`wexp_add`, `wexp_sum`). -/
theorem integrable_weight_mul_tpow (x y : Fin k → Fin d) :
    Integrable (fun z : HE d => weight z • tpow k (tau z) x y) := by
  refine integrable_weight_mul_of_le (C := 1) (fun z hz => norm_tpow_tau_apply_le hz x y) ?_
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_posCone d)
  show ContinuousOn (fun z : HE d => ∏ s, tau z (x s) (y s)) (posCone d)
  exact continuousOn_finsetProd Finset.univ fun s _ =>
    (continuous_id.matrix_elem (x s) (y s)).comp_continuousOn (continuousOn_tau d)

/-- `σ_0 = 1` (the paper's convention; `τ^{⊗0} = 1` and `E[1] = 1`). -/
theorem sigmaW_zero (d : ℕ) : sigmaW d 0 = 1 := by
  ext x y
  rw [Subsingleton.elim x y, sigmaW_apply, Matrix.one_apply_eq]
  simp only [Fin.prod_univ_zero]
  exact wexp_const 1

/-- **W4.1.** `σ_k` is Hermitian: `conj σ_k(y, x) = E[conj (τ^{⊗k})_{yx}] = E[(τ^{⊗k})_{xy}]`
(`star_wexp`, `tpow_isHermitian`, `tau_isHermitian`). -/
theorem sigmaW_isHermitian (d k : ℕ) : (sigmaW d k).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  rw [sigmaW_apply_tpow, sigmaW_apply_tpow, star_wexp]
  congr 1
  funext z
  exact (tpow_isHermitian (tau_isHermitian z)).apply x y

/-- **W4.1.** `Tr σ_k = E[Tr τ^{⊗k}] = E[(Tr τ)^k] = 1` (`wexp_sum`, `trace_tpow`, `trace_tau`,
`wexp_congr`, `wexp_const`). Needs `d ≥ 1`. -/
theorem trace_sigmaW (d k : ℕ) [NeZero d] : (sigmaW d k).trace = 1 := by
  have h1 : (sigmaW d k).trace =
      wexp (fun z : HE d => ∑ x : Fin k → Fin d, tpow k (tau z) x x) :=
    (wexp_sum (F := fun (x : Fin k → Fin d) (z : HE d) => tpow k (tau z) x x) Finset.univ
      (fun x _ => integrable_weight_mul_tpow x x)).symm
  rw [h1]
  have h2 : ∀ z ∈ posCone d, (∑ x : Fin k → Fin d, tpow k (tau z) x x) = (1 : ℂ) := by
    intro z hz
    have h := trace_tpow (k := k) (tau z)
    rw [trace_tau hz, one_pow] at h
    exact h
  rw [wexp_congr h2, wexp_const]

/-- **W4.2.** `σ_k ≻ 0`: for `v ≠ 0`, `v† σ_k v = E[v† τ^{⊗k} v]` (`wexp_sum`, `wexp_const_mul`,
`integrable_weight_mul_tpow`), and `v† τ^{⊗k} v > 0` on the cone (`tpow_posDef`, `tau_posDef`), so
the expectation is positive (`wexp_pos`). Holds for every `d` and `k`. -/
theorem sigmaW_posDef (d k : ℕ) : (sigmaW d k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (sigmaW_isHermitian d k) fun v hv => ?_
  have hint : ∀ p : (Fin k → Fin d) × (Fin k → Fin d),
      Integrable (fun z : HE d => weight z • tpow k (tau z) p.1 p.2) :=
    fun p => integrable_weight_mul_tpow p.1 p.2
  have hE : star v ⬝ᵥ (sigmaW d k *ᵥ v) =
      wexp (fun z : HE d => star v ⬝ᵥ (tpow k (tau z) *ᵥ v)) := by
    have h1 := UBWishartAux.wexp_sum_const_mul
      (fun p : (Fin k → Fin d) × (Fin k → Fin d) => star (v p.1) * v p.2)
      (fun p (z : HE d) => tpow k (tau z) p.1 p.2) hint
    simp only [UBWishartAux.dotProduct_mulVec_eq_sum]
    exact h1.symm
  rw [hE]
  refine wexp_pos (fun z hz => (tpow_posDef (tau_posDef hz)).dotProduct_mulVec_pos hv) ?_
  refine (integrable_finsetSum Finset.univ fun p _ =>
    UBWishartAux.integrable_const_mul (star (v p.1) * v p.2) (hint p)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [UBWishartAux.dotProduct_mulVec_eq_sum, Finset.smul_sum]

/-- **W4.3.** Permutation invariance: `σ_k(x ∘ π, y ∘ π) = σ_k(x, y)` (`tpow_apply_comp_perm`). -/
theorem sigmaW_perm (π : Equiv.Perm (Fin k)) (x y : Fin k → Fin d) :
    sigmaW d k (x ∘ π) (y ∘ π) = sigmaW d k x y := by
  simp only [sigmaW_apply_tpow, tpow_apply_comp_perm]

/-- **W4.4.** Marginals: tracing out slot `s` of `σ_{k+1}` gives `σ_k`
(`sum_prodOp_apply_insertNth`, `trace_tau`, `wexp_sum`). Needs `d ≥ 1`. -/
theorem sigmaW_marginal (d : ℕ) [NeZero d] (s : Fin (k + 1)) :
    partialTraceSlot s (sigmaW d (k + 1)) = sigmaW d k := by
  ext x y
  rw [partialTraceSlot_apply]
  have h1 : (∑ a : Fin d, sigmaW d (k + 1) (Fin.insertNth s a x) (Fin.insertNth s a y)) =
      wexp (fun z : HE d => ∑ a : Fin d,
        tpow (k + 1) (tau z) (Fin.insertNth s a x) (Fin.insertNth s a y)) :=
    (wexp_sum (F := fun (a : Fin d) (z : HE d) =>
      tpow (k + 1) (tau z) (Fin.insertNth s a x) (Fin.insertNth s a y)) Finset.univ
      (fun a _ => integrable_weight_mul_tpow _ _)).symm
  rw [h1, sigmaW_apply_tpow]
  refine wexp_congr fun z hz => ?_
  rw [sum_prodOp_apply_insertNth (fun _ : Fin (k + 1) => tau z) s x y, trace_tau hz, one_mul]

/-- **W4.5, unitary invariance of the ensemble.** `E[F(U · U†)] = E[F]` for every unitary `U`
and every `F` (no integrability needed): the weight is conjugation invariant (`weight_conjIso`)
and `conjIso hU` preserves Lebesgue measure (`measurePreserving_conjIso`,
`MeasurePreserving.integral_comp'`). With `tau_conjIso` this is `E[G(U τ U†)] = E[G(τ)]`. -/
theorem wexp_conj_invariant {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (F : HE d → ℂ) :
    wexp (fun x => F (conjIso hU x)) = wexp F := by
  simp only [wexp_def]
  congr 1
  calc ∫ x, weight x • F (conjIso hU x) = ∫ x, weight (conjIso hU x) • F (conjIso hU x) := by
        simp only [weight_conjIso]
    _ = ∫ x, weight x • F x :=
        (measurePreserving_conjIso hU).integral_comp
          (conjIso hU).toHomeomorph.measurableEmbedding (fun y => weight y • F y)

/-- **W4.5.** Unitary invariance: `U^{⊗k} σ_k U^{⊗k}† = σ_k` for every unitary `U`. Entrywise,
`(U^{⊗k} σ_k U^{⊗k}†)_{xy} = E[(U^{⊗k} τ^{⊗k} U^{⊗k}†)_{xy}]` (`wexp_sum`, `wexp_const_mul`,
`integrable_weight_mul_tpow`) `= E[((U τ U†)^{⊗k})_{xy}]` (`tpow_conj`)
`= E[(τ(U · U†)^{⊗k})_{xy}]` (`tau_conjIso`) `= σ_k(x, y)` (`wexp_conj_invariant`). -/
theorem sigmaW_conj_tpow (k : ℕ) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (prodOp fun _ : Fin k => U) * sigmaW d k * (prodOp fun _ : Fin k => U)ᴴ = sigmaW d k := by
  ext x y
  rw [UBWishartAux.mul_mul_apply_eq_sum]
  have h1 := UBWishartAux.wexp_sum_const_mul
    (fun p : (Fin k → Fin d) × (Fin k → Fin d) =>
      (prodOp fun _ : Fin k => U) x p.1 * (prodOp fun _ : Fin k => U)ᴴ p.2 y)
    (fun p (z : HE d) => tpow k (tau z) p.1 p.2) (fun p => integrable_weight_mul_tpow p.1 p.2)
  have h2 : ∀ z : HE d, (∑ p : (Fin k → Fin d) × (Fin k → Fin d),
      ((prodOp fun _ : Fin k => U) x p.1 * (prodOp fun _ : Fin k => U)ᴴ p.2 y) *
        tpow k (tau z) p.1 p.2) = tpow k (tau (conjIso hU z)) x y := by
    intro z
    rw [← UBWishartAux.mul_mul_apply_eq_sum (prodOp fun _ : Fin k => U) (tpow k (tau z))
      (prodOp fun _ : Fin k => U)ᴴ x y, tau_conjIso, tpow_conj]
  have h3 : wexp (fun z : HE d => ∑ p : (Fin k → Fin d) × (Fin k → Fin d),
      ((prodOp fun _ : Fin k => U) x p.1 * (prodOp fun _ : Fin k => U)ᴴ p.2 y) *
        tpow k (tau z) p.1 p.2) = sigmaW d k x y :=
    (congrArg wexp (funext h2)).trans (wexp_conj_invariant hU (fun z => tpow k (tau z) x y))
  exact h1.symm.trans h3

/-- **W4.5** (spec form): `σ_k` commutes with `U^{⊗k}` for every unitary `U`. -/
theorem sigmaW_commute_tpow (k : ℕ) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    Commute (sigmaW d k) (prodOp fun _ : Fin k => U) := by
  have hU' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  have hP : (prodOp fun _ : Fin k => U)ᴴ * (prodOp fun _ : Fin k => U) = 1 :=
    prodOp_isometry (X := fun _ : Fin k => U) fun _ => hU'
  have h := sigmaW_conj_tpow k hU
  show sigmaW d k * (prodOp fun _ : Fin k => U) = (prodOp fun _ : Fin k => U) * sigmaW d k
  calc sigmaW d k * (prodOp fun _ : Fin k => U)
      = (prodOp fun _ : Fin k => U) * sigmaW d k * (prodOp fun _ : Fin k => U)ᴴ *
          (prodOp fun _ : Fin k => U) := by rw [h]
    _ = (prodOp fun _ : Fin k => U) * sigmaW d k *
          ((prodOp fun _ : Fin k => U)ᴴ * (prodOp fun _ : Fin k => U)) :=
        Matrix.mul_assoc _ _ _
    _ = (prodOp fun _ : Fin k => U) * sigmaW d k := by rw [hP, Matrix.mul_one]

end

end Indefinite.UB
