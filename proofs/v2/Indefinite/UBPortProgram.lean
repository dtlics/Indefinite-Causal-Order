import Indefinite.UBPortProgramA

/-!
# Port programs: the retrieval map and the Gram operator (`UBPortProgram`)

Upper-bound track, wave 2.  The programs `T̂_C`, `T_C`, the partial expectation `E_C` and A0 are
in `UBPortProgramA` (imported here; consumers import this file only).  This file adds the
retrieval map `R_C`, the Gram operator `G_C = R_C† R_C` and the junk vector `λ_C`, with UB A1
(`R_C T_C = Λ_C V_C`), A1' (`λ_C` is a unit vector and `E_C G_C = 1`) and B7.1.

**Plan.**  Tier C outline, Part 5.5, row `UBPortProgram` ("port programs, retrieval map
`R_C`, Gram operator `G_C`"; imports `TCFunCalc`, `UBProdOp`).  Source plan
upper-bound outline, §5.2, module 7 (`retrieval`, `gram`, `junkVec`, `retrieval_progT` (A1),
`junkVec_norm` (A1'), `retrieval_gram`, `expect_gram`), with D5, D6 of §1.1, A1 and A1' of §2.1,
and B7.1 (`σ_k^{1/2} G σ_k^{1/2} = k⁻¹ ∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ σ_{k−1,ŝ}`, used by
`UBMiddleProgram`).

**Paper.**  Appendix G.1 (`sections/decoder.tex`, "Selecting one port coherently"),
eq. `ub-retrieval`: `R_C = k^{-1/2} ⊕_{s=1}^k (⟨Ω|_{target, I_s} ⊗ σ_{k−1,ŝ}^{1/2}) σ_k^{-1/2}`
and `G_C = R_C† R_C`.  "Summand `s` routes the `s`th returned port to the target and preserves
`s` coherently", and "Thus `R_C T_C = Λ_C V_C`".  Section 4.1 (`sections/ports.tex`),
eq. `upper-port`: `U_C √G_C T_C = Λ_C V_C` with `T_C† G_C T_C = I` (here `progT_gram`; the polar
decoder `U_C` is in `UBPortDecoder`).

## Conventions

* The output of `R_C` is `Fin d × PortJunk d k'`: the new target `t'` (the returned port `o s`)
  and the success label `z = (s, x', o')` with `s : Fin (k' + 1)` the selected port, `x'` the
  `k'` unused retained halves (after `σ_{k−1}^{1/2}`) and `o'` the `k'` unused ports.
  `PortJunk d k'` is the `inl` part of the plan's `Z_C`; the sum type `Z_C` and the failure
  branch are defined in `UBPortDecoder`.  Slots are split off with `Fin.insertNth` and
  `Fin.removeNth` (`UBProdOp`).
* The input of `R_C` is `(Fin d × ℐ) × 𝒪`, the output of `T̂_C`.  `R_C` routes the ports, so
  `R_C† R_C = G_C ⊗ 1_𝒪` with `G_C` on `Fin d × ℐ` (`retrieval_gram`).
* `G_C = k⁻¹ (1 ⊗ σ_k^{-1/2}) (∑_s omegaSlot s σ_{k−1}) (1 ⊗ σ_k^{-1/2})` is the definition
  (UB D5); `retrieval_gram` proves that it is `R_C† R_C`.
* `omegaSlot s M = |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ` with `|Ω⟩ = ∑_i |i, i⟩` unnormalized.  In terms of
  `UBSchur.omegaOp` (not imported here) it is
  `reindex (regSlotEquiv (Fin d) (Fin d) s) (regSlotEquiv (Fin d) (Fin d) s) (omegaOp d ⊗ₖ M)`,
  entrywise by `omegaSlot_apply` and `omegaOp_apply`.
* The junk vector `P.junkVec C z e'` is the `inl` component `λ_C(inl z, e')`, with the unused
  environments `e' : Fin k' → I`; `λ_C(inr _, _) = 0` is set in `UBPortDecoder`.  It depends on
  `C` through the calls on the unused ports (UB D6).
* The partial expectation `P.expect Y` of `UBPortProgramA` is the same formula as
  `UBSchur.ptExp P.sigma Y`, so a module importing both gets the plan's `expect_eq` by `rfl`.

## Contents

* `PortJunk`, the scale `portScale k' = k^{-1/2}` (`star_portScale_mul_self`,
  `norm_portScale_sq`);
* `omegaSlot` with `omegaSlot_apply`, `omegaSlot_smul`, `omegaSlot_posSemidef`;
* `PortData.retrieval` (`R_C`, `retrieval_apply`), `PortData.gram` (`G_C`, `gram_apply`,
  `gram_posSemidef`, `gram_isHermitian`), `PortData.junkVec` (`λ_C`);
* **A1** `retrieval_progT`: `((R_C ⊗ 1_ℰ) T_C) ((t', z), e) t = C (e s) t' t · λ_C(z, e_ŝ)`;
* **A1'** `junkVec_norm` and `expect_gram` (`E_C G_C = 1`), with `progHat_gram` and
  `progT_gram` (`T_C† G_C T_C = 1`);
* `retrieval_gram` (`R_C† R_C = G_C ⊗ 1_𝒪`) and **B7.1** `rt_gram_rt`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

variable {d k' : ℕ}

/-! ### Success labels and the scale `k^{-1/2}` -/

/-- **UB D5, D6.**  The success labels `(s, x', o')` of a retrieval: the selected port
`s : Fin (k' + 1)`, the `k'` unused retained halves `x'` and the `k'` unused ports `o'` (the
`inl` part of the plan's `Z_C = (Fin k × ℐ' × 𝒪') ⊕ (ℐ × 𝒪)`). -/
abbrev PortJunk (d k' : ℕ) : Type :=
  Fin (k' + 1) × (Fin k' → Fin d) × (Fin k' → Fin d)

/-- The scale `k^{-1/2}` of `R_C` and `λ_C`, for `k = k' + 1` ports. -/
def portScale (k' : ℕ) : ℂ :=
  ((Real.sqrt ((k' : ℝ) + 1))⁻¹ : ℝ)

/-- `|k^{-1/2}|² = k⁻¹`, in the form used for `R_C† R_C`. -/
theorem star_portScale_mul_self (k' : ℕ) :
    star (portScale k') * portScale k' = ((k' : ℂ) + 1)⁻¹ := by
  have h : Real.sqrt ((k' : ℝ) + 1) * Real.sqrt ((k' : ℝ) + 1) = (k' : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  rw [portScale, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, h]
  push_cast
  try ring

/-- `‖k^{-1/2}‖² = k⁻¹`, in the form used for `‖λ_C‖²`. -/
theorem norm_portScale_sq (k' : ℕ) : ‖portScale k'‖ ^ 2 = ((k' : ℝ) + 1)⁻¹ := by
  have h0 : (0 : ℝ) ≤ (k' : ℝ) + 1 := by positivity
  rw [portScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt h0]

/-- Summing over the slot `s` of a tuple against `δ_{t, z s}` inserts `t` at `s`. -/
private theorem sum_ite_slot {β : Type*} [AddCommMonoid β] (s : Fin (k' + 1)) (t : Fin d)
    (F : (Fin (k' + 1) → Fin d) → β) :
    ∑ z : Fin (k' + 1) → Fin d, (if t = z s then F z else 0) =
      ∑ y : Fin k' → Fin d, F (Fin.insertNth s t y) := by
  rw [sum_insertNth s]
  simp only [Fin.insertNth_apply_same]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The routing of the ports is a bijection: `∑_{t', o'} δ_{o, ins s t' o'} δ_{o₂, ins s t' o'} K
= δ_{o o₂} K`. -/
private theorem sum_ins_ite_ite (s : Fin (k' + 1)) (o o₂ : Fin (k' + 1) → Fin d) (K : ℂ) :
    ∑ t' : Fin d, ∑ o' : Fin k' → Fin d,
      (if o = Fin.insertNth s t' o' then (if o₂ = Fin.insertNth s t' o' then K else 0) else 0) =
      (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) o o₂ * K := by
  rw [← sum_insertNth s (fun z => if o = z then (if o₂ = z then K else 0) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : o = o₂
  · simp [h]
  · simp [h, Ne.symm h]

/-- The unnormalized `|Ω⟩ = ∑_i |i, i⟩` as a vector. -/
private def omegaVec (d : ℕ) : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-! ### `|Ω⟩⟨Ω|` on the target and one retained half -/

/-- **UB D5.**  `omegaSlot s M = |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ` on the target and the `k' + 1` retained
halves, with `|Ω⟩ = ∑_i |i, i⟩` on the target and retained half `s`, and `M` on the other `k'`
retained halves (in their order):
`omegaSlot s M (t, x) (t₂, x₂) = δ_{t, x s} δ_{t₂, x₂ s} M (x_ŝ) (x₂_ŝ)`. -/
def omegaSlot (s : Fin (k' + 1)) (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = p.2 s ∧ q.1 = q.2 s then M (s.removeNth p.2) (s.removeNth q.2) else 0

@[simp] theorem omegaSlot_apply (s : Fin (k' + 1))
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) (t : Fin d) (x : Fin (k' + 1) → Fin d)
    (t₂ : Fin d) (x₂ : Fin (k' + 1) → Fin d) :
    omegaSlot s M (t, x) (t₂, x₂) =
      if t = x s ∧ t₂ = x₂ s then M (s.removeNth x) (s.removeNth x₂) else 0 :=
  rfl

theorem omegaSlot_smul (s : Fin (k' + 1)) (c : ℂ)
    (M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ) :
    omegaSlot s (c • M) = c • omegaSlot s M := by
  ext ⟨t, x⟩ ⟨t₂, x₂⟩
  simp only [omegaSlot_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- `|Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ M_ŝ` is positive semidefinite with `M`. -/
theorem omegaSlot_posSemidef (s : Fin (k' + 1))
    {M : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ} (hM : M.PosSemidef) :
    (omegaSlot s M).PosSemidef := by
  have h : omegaSlot s M =
      (Matrix.vecMulVec (omegaVec d) (star (omegaVec d)) ⊗ₖ M).submatrix
        (regSlotEquiv (Fin d) (Fin d) s).symm (regSlotEquiv (Fin d) (Fin d) s).symm := by
    ext ⟨t, x⟩ ⟨t₂, x₂⟩
    by_cases h1 : t = x s <;> by_cases h2 : t₂ = x₂ s <;>
      simp [omegaSlot_apply, Matrix.vecMulVec_apply, omegaVec, h1, h2]
  rw [h]
  exact ((Matrix.posSemidef_vecMulVec_self_star _).kronecker hM).submatrix _

namespace PortData

variable (P : PortData d k')

/-! ### The retrieval map `R_C` and the Gram operator `G_C` (UB D5) -/

/-- **UB D5, the retrieval map** (eq. `ub-retrieval`):
`R_C = k^{-1/2} ⊕_s (⟨Ω|_{𝒯ℐ_s} ⊗ (σ_{k−1}^{1/2})_{ℐ_ŝ}) σ_k^{-1/2}`, followed by routing the
port `s` to the output target and keeping `s`.  From `(target × ℐ) × 𝒪` to
`target × PortJunk`:
`R_C (t', (s, x', o')) ((t, x), o) = k^{-1/2} δ_{o, insertNth s t' o'}
  ∑_y rt' x' y · irt (insertNth s t y) x`. -/
def retrieval :
    Matrix (Fin d × PortJunk d k') ((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d))
      ℂ :=
  Matrix.of fun p q =>
    if q.2 = (Fin.insertNth p.2.1 p.1 p.2.2.2 : Fin (k' + 1) → Fin d) then
      portScale k' * ∑ y : Fin k' → Fin d,
        P.rt' p.2.2.1 y * P.irt (Fin.insertNth p.2.1 q.1.1 y) q.1.2
    else 0

@[simp] theorem retrieval_apply (t' : Fin d) (s : Fin (k' + 1)) (x' o' : Fin k' → Fin d)
    (t : Fin d) (x o : Fin (k' + 1) → Fin d) :
    P.retrieval (t', (s, x', o')) ((t, x), o) =
      if o = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) then
        portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x
      else 0 :=
  rfl

/-- **UB D5, the Gram operator** on the target and the retained halves:
`G_C = k⁻¹ σ_k^{-1/2} (∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ (σ_{k−1})_{ℐ_ŝ}) σ_k^{-1/2}` (with `σ_k^{-1/2}` on
`ℐ`).  It is `R_C† R_C` up to the identity on the ports (`retrieval_gram`). -/
def gram : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ :=
  ((k' : ℂ) + 1)⁻¹ •
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt) * (∑ s, omegaSlot s P.sigma') *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt))

/-- The Gram operator entrywise (UB D5, [impl]):
`G ((t, x), (t₂, x₂)) = k⁻¹ ∑_s ∑_{y, y'} irt x (insertNth s t y) σ_{k−1} y y'
  irt (insertNth s t₂ y') x₂`. -/
theorem gram_apply (t : Fin d) (x : Fin (k' + 1) → Fin d) (t₂ : Fin d)
    (x₂ : Fin (k' + 1) → Fin d) :
    P.gram (t, x) (t₂, x₂) =
      ((k' : ℂ) + 1)⁻¹ * ∑ s : Fin (k' + 1), ∑ y : Fin k' → Fin d, ∑ y' : Fin k' → Fin d,
        P.irt x (Fin.insertNth s t y) * P.sigma' y y' * P.irt (Fin.insertNth s t₂ y') x₂ := by
  rw [gram, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply, UBPortProgramAux.sum_mul_one_kron]
  simp only [Matrix.mul_apply, UBPortProgramAux.sum_one_kron_mul, Matrix.sum_apply,
    omegaSlot_apply]
  calc _ = ∑ z : Fin (k' + 1) → Fin d, ∑ w : Fin (k' + 1) → Fin d, ∑ s : Fin (k' + 1),
          P.irt x w * (if t = w s ∧ t₂ = z s then
            P.sigma' (s.removeNth w) (s.removeNth z) else 0) * P.irt z x₂ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ s : Fin (k' + 1), ∑ w : Fin (k' + 1) → Fin d, ∑ z : Fin (k' + 1) → Fin d,
          P.irt x w * (if t = w s ∧ t₂ = z s then
            P.sigma' (s.removeNth w) (s.removeNth z) else 0) * P.irt z x₂ := by
        rw [UBPortProgramAux.sum_comm_three]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have e1 : ∀ w z : Fin (k' + 1) → Fin d, P.irt x w *
            (if t = w s ∧ t₂ = z s then P.sigma' (s.removeNth w) (s.removeNth z) else 0) *
            P.irt z x₂ = if t = w s then (if t₂ = z s then P.irt x w *
              P.sigma' (s.removeNth w) (s.removeNth z) * P.irt z x₂ else 0) else 0 := by
          intro w z
          by_cases h1 : t = w s <;> by_cases h2 : t₂ = z s <;> simp [h1, h2]
        simp only [e1, Finset.sum_ite_irrel, Finset.sum_const_zero]
        rw [sum_ite_slot]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_ite_slot]
        simp only [Fin.removeNth_insertNth]

/-- `G_C ⪰ 0`. -/
theorem gram_posSemidef : P.gram.PosSemidef := by
  have hB : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt)ᴴ =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, P.irt_herm.eq]
  have hW : (∑ s, omegaSlot s P.sigma').PosSemidef :=
    Matrix.posSemidef_sum _ fun s _ => omegaSlot_posSemidef s P.sigma'_posSemidef
  have h := hW.conjTranspose_mul_mul_same ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt)
  rw [hB] at h
  have hc : (0 : ℂ) ≤ ((k' : ℂ) + 1)⁻¹ := by
    rw [← star_portScale_mul_self k']
    exact star_mul_self_nonneg _
  rw [gram]
  exact h.smul hc

theorem gram_isHermitian : P.gram.IsHermitian :=
  P.gram_posSemidef.isHermitian

/-- The Gram matrix of the amplitudes of one summand of `R_C` (summed over the unused retained
halves `x'`). -/
private theorem sum_star_retrAmp_mul (s : Fin (k' + 1)) (t : Fin d) (x : Fin (k' + 1) → Fin d)
    (t₂ : Fin d) (x₂ : Fin (k' + 1) → Fin d) :
    ∑ x' : Fin k' → Fin d,
      star (∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x) *
        ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t₂ y) x₂ =
      ∑ y : Fin k' → Fin d, ∑ y' : Fin k' → Fin d,
        P.irt x (Fin.insertNth s t y) * P.sigma' y y' * P.irt (Fin.insertNth s t₂ y') x₂ := by
  have hs : ∀ y y' : Fin k' → Fin d,
      ∑ x' : Fin k' → Fin d, star (P.rt' x' y) * P.rt' x' y' = P.sigma' y y' := by
    intro y y'
    rw [PortData.sigma', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [P.rt'_herm.apply]
  calc _ = ∑ x' : Fin k' → Fin d, ∑ y : Fin k' → Fin d, ∑ y' : Fin k' → Fin d,
          P.irt x (Fin.insertNth s t y) * (star (P.rt' x' y) * P.rt' x' y') *
            P.irt (Fin.insertNth s t₂ y') x₂ := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [star_mul', P.irt_herm.apply]
        ring
    _ = ∑ y : Fin k' → Fin d, ∑ y' : Fin k' → Fin d, ∑ x' : Fin k' → Fin d,
          P.irt x (Fin.insertNth s t y) * (star (P.rt' x' y) * P.rt' x' y') *
            P.irt (Fin.insertNth s t₂ y') x₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hs]

/-- **UB D5**: `R_C† R_C = G_C ⊗ 1_𝒪` (the plan's "prove `Rᴴ R = G ⊗ₖ 1` once"): the routing of
the ports is a bijection of basis labels, and `|k^{-1/2}|² = k⁻¹`. -/
theorem retrieval_gram :
    P.retrievalᴴ * P.retrieval =
      P.gram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) := by
  ext ⟨⟨t, x⟩, o⟩ ⟨⟨t₂, x₂⟩, o₂⟩
  rw [Matrix.mul_apply, Matrix.kronecker_apply, gram_apply]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, retrieval_apply]
  calc _ = ∑ s : Fin (k' + 1), ∑ x' : Fin k' → Fin d, ∑ t' : Fin d, ∑ o' : Fin k' → Fin d,
          star (if o = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) then
            portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x
            else 0) *
          (if o₂ = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) then
            portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t₂ y) x₂
            else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : Fin (k' + 1), ∑ x' : Fin k' → Fin d,
          (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) o o₂ *
          (star (portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x) *
            (portScale k' *
              ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t₂ y) x₂)) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [← sum_ins_ite_ite s]
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun o' _ => ?_
        split_ifs <;> simp
    _ = ∑ s : Fin (k' + 1),
          (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ) o o₂ *
          (star (portScale k') * portScale k') *
          ∑ x' : Fin k' → Fin d,
            star (∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x) *
            ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t₂ y) x₂ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [star_mul']
        ring
    _ = _ := by
        simp only [sum_star_retrAmp_mul, star_portScale_mul_self]
        rw [← Finset.mul_sum]
        ring

/-- **UB B7.1**: `σ_k^{1/2} G_C σ_k^{1/2} = k⁻¹ ∑_s |Ω⟩⟨Ω|_{𝒯ℐ_s} ⊗ (σ_{k−1})_{ℐ_ŝ}` (from
`rt * irt = irt * rt = 1`; the block identity of `UBMiddleProgram`). -/
theorem rt_gram_rt :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.rt) * P.gram * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.rt) =
      ((k' : ℂ) + 1)⁻¹ • ∑ s, omegaSlot s P.sigma' := by
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.rt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, P.rt_irt, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.rt) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, P.irt_rt, Matrix.one_kronecker_one]
  rw [gram, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2,
    Matrix.mul_one]

/-! ### The junk vector `λ_C` (UB D6) -/

/-- **UB D6, the junk vector** (success part):
`λ_C(inl (s, x', o'), e') = k^{-1/2} progCalls rt' C x' o' e'`, the purified `(k−1)`-port
program `(σ_{k−1}^{1/2} ⊗ 1)|Ω⟩^{⊗k'}` after the calls on its ports, with the unused environments
`e' : Fin k' → I` ("a uniform superposition of port indices and a purified `(k−1)`-port program
on the unused ports"). -/
def junkVec {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (z : PortJunk d k')
    (e : Fin k' → I) : ℂ :=
  portScale k' * progCalls P.rt' C z.2.1 z.2.2 e

/-! ### A1 and A1' -/

/-- `irt * rt = 1` cancels the factor `σ_k^{1/2}` of the program after the calls. -/
private theorem sum_irt_mul_progCalls {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ)
    (u o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) :
    ∑ x, P.irt u x * progCalls P.rt C x o e = prodOp (fun r => C (e r)) o u := by
  have h : ∀ o'' : Fin (k' + 1) → Fin d,
      ∑ x, P.irt u x * (prodOp (fun r => C (e r)) o o'' * P.rt x o'') =
        prodOp (fun r => C (e r)) o o'' * (P.irt * P.rt) u o'' := by
    intro o''
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp only [progCalls, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h, P.irt_rt, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- `E_C ((1 ⊗ irt) W (1 ⊗ irt)) = Tr_ℐ W` (`irt σ_k irt = 1`). -/
private theorem expect_conj_irt
    (W : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ)
    (t' t : Fin d) :
    P.expect (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt) * W *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt)) t' t = ∑ z, W (t', z) (t, z) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ,
      ∀ w z, M w z = W (t', w) (t, z) := ⟨Matrix.of fun w z => W (t', w) (t, z), fun _ _ => rfl⟩
  have hentry : ∀ x₁ x₂ : Fin (k' + 1) → Fin d,
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt) * W *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P.irt)) (t', x₁) (t, x₂) =
        (P.irt * M * P.irt) x₁ x₂ := by
    intro x₁ x₂
    rw [Matrix.mul_apply, UBPortProgramAux.sum_mul_one_kron, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, UBPortProgramAux.sum_one_kron_mul, Matrix.mul_apply]
    simp only [hM]
  have hσ : P.irt * P.sigma * P.irt = 1 := by
    rw [PortData.sigma, ← Matrix.mul_assoc, P.irt_rt, Matrix.one_mul, P.rt_irt]
  have hcyc : (P.sigma * (P.irt * M * P.irt)).trace = (P.irt * P.sigma * P.irt * M).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [expect_apply]
  simp only [hentry]
  calc _ = (P.sigma * (P.irt * M * P.irt)).trace := by
        rw [Matrix.trace, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
    _ = M.trace := by rw [hcyc, hσ, Matrix.one_mul]
    _ = ∑ z, W (t', z) (t, z) := by
        simp only [Matrix.trace, Matrix.diag_apply, hM]

/-- **UB A1** (`R_C T_C = Λ_C V_C`, eq. `ub-retrieval`): summand `s` of `R_C` applied to the
program after the calls returns the call on port `s`, with Kraus operator `C (e s)`, next to the
junk vector of the other ports, whose environments are `e` without slot `s`:
`((R_C ⊗ 1_ℰ) T_C) ((t', z), e) t = C (e s) t' t · λ_C(z, e_ŝ)` for `z = (s, x', o')`.  Only
`irt * rt = 1` is used; `C` need not be complete. -/
theorem retrieval_progT {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) (t' : Fin d) (z : PortJunk d k')
    (e : Fin (k' + 1) → I) (t : Fin d) :
    ((P.retrieval ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C)
        ((t', z), e) t =
      C (e z.1) t' t * P.junkVec C z (z.1.removeNth e) := by
  obtain ⟨s, x', o'⟩ := z
  rw [Matrix.mul_apply, UBPortProgramAux.sum_kron_one_mul]
  calc _ = ∑ x : Fin (k' + 1) → Fin d,
          P.retrieval (t', (s, x', o')) ((t, x), Fin.insertNth s t' o') *
            P.progT C (((t, x), Fin.insertNth s t' o'), e) t := by
        rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single (Fin.insertNth s t' o')]
        · rw [Fintype.sum_prod_type, Fintype.sum_eq_single t]
          intro t₁ ht
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [progT_apply, if_neg ht, mul_zero]
        · intro o ho
          refine Finset.sum_eq_zero fun p _ => ?_
          obtain ⟨t₁, x⟩ := p
          rw [retrieval_apply, if_neg ho, zero_mul]
    _ = ∑ x : Fin (k' + 1) → Fin d,
          (portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s t y) x) *
            progCalls P.rt C x (Fin.insertNth s t' o') e := by
        simp only [retrieval_apply, progT_apply, if_true]
    _ = portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y *
          ∑ x : Fin (k' + 1) → Fin d,
            P.irt (Fin.insertNth s t y) x * progCalls P.rt C x (Fin.insertNth s t' o') e := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y *
          prodOp (fun r => C (e r)) (Fin.insertNth s t' o') (Fin.insertNth s t y) := by
        simp only [sum_irt_mul_progCalls]
    _ = C (e s) t' t * (portScale k' * ∑ y : Fin k' → Fin d,
          prodOp (fun r => C (e (s.succAbove r))) o' y * P.rt' x' y) := by
        simp only [prodOp_apply_insertNth, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = C (e s) t' t * P.junkVec C (s, x', o') (s.removeNth e) := rfl

/-- **UB A1'**: `λ_C` is a unit vector,
`∑_{z, e'} |λ_C(z, e')|² = k⁻¹ ∑_s Tr σ_{k−1} = 1` (A0 for the `k'` unused ports). -/
theorem junkVec_norm {I : Type*} [Fintype I] {C : I → Matrix (Fin d) (Fin d) ℂ}
    (hC : ∑ i, (C i)ᴴ * C i = 1) :
    ∑ z : PortJunk d k', ∑ e : Fin k' → I, ‖P.junkVec C z e‖ ^ 2 = 1 := by
  have h1 := sum_norm_sq_progCalls P.rt' hC
  rw [P.rt'_herm.eq, P.tr', Complex.one_re] at h1
  have hk : ((k' : ℝ) + 1) ≠ 0 := by positivity
  simp only [junkVec, norm_mul, mul_pow, norm_portScale_sq]
  simp only [← Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ hk

/-- **UB A1'**: `E_C G_C = 1` (`Tr_ℐ[(1 ⊗ σ_k) G_C] = k⁻¹ ∑_s Tr_{ℐ_s}|Ω⟩⟨Ω| · Tr σ_{k−1}`,
using `σ_k σ_k^{-1/2} = σ_k^{1/2}` and `σ_k^{-1/2} σ_k^{1/2} = 1`). -/
theorem expect_gram : P.expect P.gram = 1 := by
  have htr : ∑ y : Fin k' → Fin d, P.sigma' y y = 1 := P.trace_sigma'
  ext t' t
  rw [gram, expect_smul, Matrix.smul_apply, smul_eq_mul, expect_conj_irt]
  simp only [Matrix.sum_apply, omegaSlot_apply]
  rw [Finset.sum_comm]
  have hs : ∀ s : Fin (k' + 1), ∑ z : Fin (k' + 1) → Fin d,
      (if t' = z s ∧ t = z s then P.sigma' (s.removeNth z) (s.removeNth z) else 0) =
      (1 : Matrix (Fin d) (Fin d) ℂ) t' t := by
    intro s
    simp only [ite_and]
    rw [sum_ite_slot]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth, Matrix.one_apply]
    by_cases h : t' = t
    · subst h
      simp only [if_true, htr]
    · simp only [h, Ne.symm h, if_false, Finset.sum_const_zero]
  have hk : ((k' : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k'
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hk, one_mul]

/-- `T̂_C† (G_C ⊗ 1_𝒪) T̂_C = 1`. -/
theorem progHat_gram :
    P.progHatᴴ * (P.gram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) *
      P.progHat = 1 := by
  rw [P.progHat_expect, P.expect_gram]

/-- **Eq. `upper-port`, `T_C† G_C T_C = I`** (UB A1'). -/
theorem progT_gram {I : Type*} [Fintype I] [DecidableEq I] {C : I → Matrix (Fin d) (Fin d) ℂ}
    (hC : ∑ i, (C i)ᴴ * C i = 1) :
    (P.progT C)ᴴ *
        ((P.gram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) *
      P.progT C = 1 := by
  rw [P.progT_expect hC, P.expect_gram]

end PortData

end

end Indefinite.UB
