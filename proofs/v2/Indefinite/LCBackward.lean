import Indefinite.LCBackwardA
import Indefinite.LCErrorTests

/-!
# Lower core: `BackwardData` and eq. `(backward)` (`LCBackward`)

Claim C13 (eq. `(backward)`) of the lower bound: when the coefficients `B_{α t}` of a
differential operator `𝒟 = ∑_α B_α ∂_α` (`B_α = ∑_t B_{α t}`) are supported up to slot `t`,
centered at `t`, supported on the outward box only, Hermitian, flow-invariant and independent of
the reference qubit `h'`, and when the derivative insertions of the returning box are centered,
the circuit term `⟨v_π | Z_{h'} 𝒟 v_π⟩` vanishes pointwise (`BackwardData.circuit_term_zero`),
and combining this with `LCResponse.ResponseSetting.response_bound_of_circuit_zero` (C11) and
`LCErrorTests.minus_part_le` (C7) yields eq. `(backward)` (`BackwardData.backward_bound`):

  `|E ⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)`.

This file re-exports `LCBackwardA` (the product rule H7 for `slotOp`, `history` and `final`,
continuity, orthogonality of centered derivative insertions, and generic C13 cancellation).
Consumers import `Indefinite.LCBackward` only.

**Paper.**  Section 3 (`lower.tex`, `sec:causal`), eq. `(backward)`:
`B_H = ∑_t B_{Ht}` over calls to `B`, each `B_{Ht}` using only `R` and environments through `t`
and centered (`T_t† B_{Ht} T_t = 0`), derivative over calls `i` to `A` with `T_i† ∂_H T_i = 0`,
giving `⟨v | Z_{h'} 𝒟 v⟩ = 0` and `|E⟨w | Σ M | w⟩| ≤ 2 √ε (‖𝒟 v‖₂ + ‖M w‖₂)`.
Appendix B (`force.tex`, `app:variation`, `sec:both`, `sec:follow`): the same argument in either
order `π`, used in Regime 1 (`LowTest2`, `TCRegimeLow`) and in Regime 2 for the `U`-variation
in order `second` (`LCOrders`, C45).

**Plan.**  Tier C outline: Part 5.2 (row `LCBackward`: imports `LCInsertions`,
`LCResponse`, `LCErrorTests`; `hasDerivAt_final`, `BackwardData`, `circuit_term_zero`,
`backward_bound`), Part 3.5 & R22 (`LowTest2` carries full `BackwardData`), R12 (`[L24]`
`slotDeriv_gram` stays in `LAppDerivLow`), Part 5.3 (`LCWeights`, `TCInterfaces`, `LCOrders`,
`LCLemma4`), Part 5.7 (`LAppDerivLow`).  Source: lower-bound outline D7, D9, D12, C13,
FL-18, FL-24, FL-26 and §5.3 entry `LCBackward`.

## Contents

* Order roles: `retBox π = !π` (the returning box: `B` in order `first`, `A` in order `second`)
  and `outBox π = π` (the outward box).
* Qubit operators: `outZh S` (`Z_h`, definitionally equal to `LCAlignmentA.alignZh S`),
  `refZh' k D` (`Z_{h'}`), `refEnvZh'`, `refEnvXh'`, with Hermiticity, involution,
  `outZh S * refZh' k D = parityZ S`, `refZh' k D * parityX S = -(parityX S * refZh' k D)`,
  `outRefOp_refZh'_eq_lift`, `lift_mul_outRefOp_parityX`.
* `IndepH' X`: tests on `Ref k × Env` independent of `h'`, with closure lemmas (`zero`, `one`,
  `add`, `sub`, `smul`, `sum`, `mul`, `conjTranspose`, `regOp`, `kron`) and the commutations
  `IndepH'.comm_refEnvZh'`, `IndepH'.comm_refEnvXh'`.
* `BackwardData S P π fam 𝒜`: the carrier of C13 + C7–C11, with `Bcoeff`, `toResponseSetting`,
  `v`, `w`, `Dv`, `Mtest`, `Sig_eq`, `Mtest_isHermitian`, `parityZ_comm_Mtest`,
  `circuit_term_zero` (C13), `backward_bound_of_minus`, `backward_bound` (C13 + C11 + C7),
  `backward_bound_re`, and real scaling `smul` (with `smul_v`, `smul_w`, `smul_Dv`,
  `smul_Mtest`, `L2_smul_Dv`, `L2_smul_Mtest_w`).

## Conventions & deviations

* `π : Bool` is `false` = order `first` (`A` then `B`, control `0`, `B` returns) and `true` =
  order `second` (`B` then `A`, control `1`, `A` returns), matching `LCErrorTests.orderCtrl` and
  `LCAlignmentA.alignCorrTarget`.
* `BackwardData` bundles flows, box derivatives `dVA`/`dVB`, output-only correction `corr` and
  generators `gen`, `ideal_parity`, and `coeff` (with `deriv_retOnly`, `comm_refZ`, `comm_refX`),
  so that `toResponseSetting` and `backward_bound` need no extra hypotheses beyond `P.ErrLE ε`
  and `LCAlignmentA`'s `alignCorr`/`alignGen`/`hasDerivAt_alignCorr_uFlow2` plug in directly.

## Proof route

* `refZh'_isHermitian`, `refZh'_mul_self`, `refZh'_anticomm_parityX`: `Matrix.mul_kronecker_mul`,
  `Matrix.conjTranspose_kronecker`, and `fin_cases` on `!![1, 0; 0, -1]` and `!![0, 1; 1, 0]`.
* `IndepH'.mul`: `Matrix.mul_apply`, `Fintype.sum_prod_type`; the middle `h''` is forced to
  equal both `h` and `h'` by `hX` and `hY`.
* `IndepH'.comm_refEnvZh'`, `IndepH'.comm_refEnvXh'`: entrywise (`Matrix.mul_apply`,
  `Fintype.sum_prod_type`, `Matrix.kroneckerMap_apply`, `Matrix.one_apply`); `Z` is diagonal
  and `X` swaps `h` with `h + 1` (`Fin.sum_univ_two`).

Private helpers go in the namespace `Indefinite.LC.LCBackwardAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LC

noncomputable section

/-! ### Order roles: returning box and outward box -/

/-- **The returning box** of order `π` (LC D12, FL-18): in order `first` (`π = false`, `A` then
`B`) box `B` (`true`) acts last and returns; in order `second` (`π = true`, `B` then `A`) box
`A` (`false`) acts last and returns. -/
def retBox (π : Bool) : Bool := !π

/-- **The outward box** of order `π`: box `A` (`false`) in order `first`, box `B` (`true`) in
order `second`. -/
def outBox (π : Bool) : Bool := π

@[simp] theorem retBox_false : retBox false = true := rfl
@[simp] theorem retBox_true : retBox true = false := rfl
@[simp] theorem outBox_false : outBox false = false := rfl
@[simp] theorem outBox_true : outBox true = true := rfl

theorem ne_retBox_iff {π b : Bool} : b ≠ retBox π ↔ b = outBox π := by
  cases π <;> cases b <;> decide

/-! ### Qubit operators and `h'`-independent tests -/

section QubitOps

variable {k D : ℕ}

/-- `Z_h` on output ⊗ reference (`S.Zh` on the target, identity on control and `Ref k`).
Definitionally equal to `LCAlignmentA.alignZh S`. -/
def outZh (S : TC.Sectors k D) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) ⊗ₖ (1 : CMatrix (Ref k))

/-- `Z_{h'}` on output ⊗ reference (Pauli `Z` on the reference qubit `h'`, identity elsewhere). -/
def refZh' (k D : ℕ) : CMatrix ((Fin 2 × Fin D) × Ref k) :=
  (1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ refQubitOp k !![1, 0; 0, -1]

/-- `Z_{h'}` on `Ref k × Env` (Pauli `Z` on `h'`, identity on `c`, `R` and all environments). -/
def refEnvZh' {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (k : ℕ) (LA LB : Type) [DecidableEq LA] [DecidableEq LB] :
    CMatrix (Ref k × TC.Env P.L (LA ⊕ LB)) :=
  refQubitOp k !![1, 0; 0, -1] ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))

/-- `X_{h'}` on `Ref k × Env` (Pauli `X` on `h'`, identity on `c`, `R` and all environments). -/
def refEnvXh' {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (k : ℕ) (LA LB : Type) [DecidableEq LA] [DecidableEq LB] :
    CMatrix (Ref k × TC.Env P.L (LA ⊕ LB)) :=
  refQubitOp k !![0, 1; 1, 0] ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))

theorem outZh_isHermitian (S : TC.Sectors k D) : (outZh S).IsHermitian := by
  show (outZh S)ᴴ = outZh S
  simp [outZh, Matrix.conjTranspose_kronecker]

theorem outZh_mul_self (S : TC.Sectors k D) : outZh S * outZh S = 1 := by
  simp only [outZh, ← Matrix.mul_kronecker_mul, Matrix.one_mul, S.Zh_mul_Zh,
    Matrix.one_kronecker_one]

theorem refZh'_isHermitian (k D : ℕ) : (refZh' k D).IsHermitian := by
  have hZ : (!![(1 : ℂ), 0; 0, -1])ᴴ = !![(1 : ℂ), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  show (refZh' k D)ᴴ = refZh' k D
  simp [refZh', refQubitOp, Matrix.conjTranspose_kronecker, hZ]

theorem refZh'_mul_self (k D : ℕ) : refZh' k D * refZh' k D = 1 := by
  have hZ : (!![(1 : ℂ), 0; 0, -1]) * !![(1 : ℂ), 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [refZh', refQubitOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hZ,
    Matrix.one_kronecker_one]

/-- `Z_h Z_{h'} = Σ` (`LCErrorTests.parityZ S`). -/
theorem outZh_mul_refZh' (S : TC.Sectors k D) : outZh S * refZh' k D = parityZ S := by
  simp only [outZh, refZh', parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem outZh_comm_refZh' (S : TC.Sectors k D) :
    outZh S * refZh' k D = refZh' k D * outZh S := by
  simp only [outZh, refZh', ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `Z_{h'}` anticommutes with `X_h X_{h'}` everywhere (including on the unused levels). -/
theorem refZh'_anticomm_parityX (S : TC.Sectors k D) :
    refZh' k D * parityX S = -(parityX S * refZh' k D) := by
  have hZX : (!![(1 : ℂ), 0; 0, -1]) * !![(0 : ℂ), 1; 1, 0] =
      -(!![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [refZh', parityX, refQubitOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hZX]
  ext p q
  simp only [Matrix.neg_apply, Matrix.kroneckerMap_apply, mul_neg]

/-- A test on `Ref k × Env` is **independent of the reference qubit `h'`** if it acts as the
identity on the `h'` coordinate of `Ref k = Fin 2 × Dat k × Fin 2`.  Every such test commutes
with `Z_{h'}` and `X_{h'}` (`IndepH'.comm_refEnvZh'`, `IndepH'.comm_refEnvXh'`). -/
def IndepH' {k L : ℕ} {Lab : Type} (X : CMatrix (Ref k × TC.Env L Lab)) : Prop :=
  ∀ (c c' : Fin 2) (u u' : TC.Dat k) (h h' : Fin 2) (κ κ' : TC.Env L Lab),
    X ((c, u, h), κ) ((c', u', h'), κ') =
      if h = h' then X ((c, u, 0), κ) ((c', u', 0), κ') else 0

section IndepH'Lemmas

variable {L : ℕ} {Lab : Type}

theorem indepH'_zero : IndepH' (0 : CMatrix (Ref k × TC.Env L Lab)) :=
  fun _ _ _ _ _ _ _ _ => by simp

theorem indepH'_one [DecidableEq Lab] : IndepH' (1 : CMatrix (Ref k × TC.Env L Lab)) := by
  intro c c' u u' h h' κ κ'
  by_cases hh : h = h'
  · subst hh; simp [Matrix.one_apply]
  · simp [hh]

theorem IndepH'.add {X Y : CMatrix (Ref k × TC.Env L Lab)} (hX : IndepH' X) (hY : IndepH' Y) :
    IndepH' (X + Y) := by
  intro c c' u u' h h' κ κ'
  rw [Matrix.add_apply, Matrix.add_apply, hX, hY]
  split_ifs <;> simp

theorem IndepH'.sub {X Y : CMatrix (Ref k × TC.Env L Lab)} (hX : IndepH' X) (hY : IndepH' Y) :
    IndepH' (X - Y) := by
  intro c c' u u' h h' κ κ'
  rw [Matrix.sub_apply, Matrix.sub_apply, hX, hY]
  split_ifs <;> simp

theorem IndepH'.smul {X : CMatrix (Ref k × TC.Env L Lab)} (hX : IndepH' X) (z : ℂ) :
    IndepH' (z • X) := by
  intro c c' u u' h h' κ κ'
  rw [Matrix.smul_apply, Matrix.smul_apply, hX]
  split_ifs <;> simp

theorem IndepH'.sum {ι : Type*} (s : Finset ι) {X : ι → CMatrix (Ref k × TC.Env L Lab)}
    (hX : ∀ i ∈ s, IndepH' (X i)) : IndepH' (∑ i ∈ s, X i) :=
  Finset.sum_induction X IndepH' (fun _ _ => IndepH'.add) indepH'_zero hX

theorem IndepH'.conjTranspose {X : CMatrix (Ref k × TC.Env L Lab)} (hX : IndepH' X) :
    IndepH' Xᴴ := by
  intro c c' u u' h h' κ κ'
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hX]
  by_cases hh : h = h'
  · simp [hh]
  · simp [hh, Ne.symm hh]

theorem IndepH'.mul [Fintype Lab] {X Y : CMatrix (Ref k × TC.Env L Lab)}
    (hX : IndepH' X) (hY : IndepH' Y) : IndepH' (X * Y) := by
  intro c c' u u' h h' κ κ'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hh : h = h'
  · subst hh
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun c'' _ => Finset.sum_congr rfl fun u'' _ => ?_
    have hcollapse : ∀ h0 : Fin 2, ∑ h'', ∑ κ'',
        X ((c, u, h0), κ) ((c'', u'', h''), κ'') * Y ((c'', u'', h''), κ'') ((c', u', h0), κ') =
        ∑ κ'', X ((c, u, 0), κ) ((c'', u'', 0), κ'') * Y ((c'', u'', 0), κ'') ((c', u', 0), κ') := by
      intro h0
      rw [Finset.sum_eq_single h0]
      · refine Finset.sum_congr rfl fun κ'' _ => ?_
        rw [hX c c'' u u'' h0 h0 κ κ'', hY c'' c' u'' u' h0 h0 κ'' κ']
        simp
      · intro h'' _ hne
        exact Finset.sum_eq_zero fun κ'' _ => by
          rw [hX c c'' u u'' h0 h'' κ κ'', if_neg (Ne.symm hne), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ h0) hm
    rw [hcollapse h, hcollapse 0]
  · rw [if_neg hh]
    refine Finset.sum_eq_zero fun c'' _ => Finset.sum_eq_zero fun u'' _ =>
      Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
    rw [hX c c'' u u'' h h'' κ κ'', hY c'' c' u'' u' h'' h' κ'' κ']
    by_cases h1 : h = h''
    · subst h1; simp [hh]
    · simp [h1]

theorem indepH'_regOp [DecidableEq Lab] (t : Fin L) (Q : CMatrix Lab) :
    IndepH' (regOp (R := Ref k) t Q) := by
  intro c c' u u' h h' κ κ'
  simp only [regOp_apply, Prod.mk.injEq]
  by_cases hh : h = h' <;> simp [hh]

/-- Any product `(M_c ⊗ A_R ⊗ 1_{h'}) ⊗ B_Env` is independent of `h'`. -/
theorem indepH'_kron (M : CMatrix (Fin 2)) (A : CMatrix (TC.Dat k)) (B : CMatrix (TC.Env L Lab)) :
    IndepH' ((M ⊗ₖ (A ⊗ₖ (1 : CMatrix (Fin 2)))) ⊗ₖ B) := by
  intro c c' u u' h h' κ κ'
  by_cases hh : h = h'
  · subst hh; simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, hh]

private theorem indepH'_comm_refQubitOp {k L : ℕ} {Lab : Type} [Fintype Lab]
    [DecidableEq Lab] {X : CMatrix (Ref k × TC.Env L Lab)} (hX : IndepH' X)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    X * (refQubitOp k Q ⊗ₖ (1 : CMatrix (TC.Env L Lab))) =
      (refQubitOp k Q ⊗ₖ (1 : CMatrix (TC.Env L Lab))) * X := by
  ext ⟨⟨c, u, h⟩, κ⟩ ⟨⟨c', u', h'⟩, κ'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, refQubitOp, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have lhs_eq :
      ∑ c'', ∑ u'', ∑ h'', ∑ κ'',
        X ((c, u, h), κ) ((c'', u'', h''), κ'') *
          ((if c'' = c' then 1 else 0) * ((if u'' = u' then 1 else 0) * Q h'' h') *
            (if κ'' = κ' then 1 else 0)) =
      X ((c, u, 0), κ) ((c', u', 0), κ') * Q h h' := by
    rw [Finset.sum_eq_single c']
    · rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single κ']
          · rw [hX c c' u u' h h κ κ']; simp
          · intro κ'' _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ κ') hm
        · intro h'' _ hne
          exact Finset.sum_eq_zero fun κ'' _ => by
            rw [hX c c' u u' h h'' κ κ'', if_neg (Ne.symm hne), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ h) hm
      · intro u'' _ hne
        exact Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun κ'' _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ u') hm
    · intro c'' _ hne
      exact Finset.sum_eq_zero fun u'' _ => Finset.sum_eq_zero fun h'' _ =>
        Finset.sum_eq_zero fun κ'' _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ c') hm
  have rhs_eq :
      ∑ c'', ∑ u'', ∑ h'', ∑ κ'',
        ((if c = c'' then 1 else 0) * ((if u = u'' then 1 else 0) * Q h h'') *
            (if κ = κ'' then 1 else 0)) *
          X ((c'', u'', h''), κ'') ((c', u', h'), κ') =
      Q h h' * X ((c, u, 0), κ) ((c', u', 0), κ') := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single h']
        · rw [Finset.sum_eq_single κ]
          · rw [hX c c' u u' h' h' κ κ']; simp
          · intro κ'' _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ κ) hm
        · intro h'' _ hne
          exact Finset.sum_eq_zero fun κ'' _ => by
            rw [hX c c' u u' h'' h' κ'' κ', if_neg hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ h') hm
      · intro u'' _ hne
        exact Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun κ'' _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    · intro c'' _ hne
      exact Finset.sum_eq_zero fun u'' _ => Finset.sum_eq_zero fun h'' _ =>
        Finset.sum_eq_zero fun κ'' _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  rw [lhs_eq, rhs_eq, mul_comm]

theorem IndepH'.comm_refEnvZh' {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {X : CMatrix (Ref k × TC.Env P.L (LA ⊕ LB))} (hX : IndepH' X) :
    X * refEnvZh' P k LA LB = refEnvZh' P k LA LB * X :=
  indepH'_comm_refQubitOp hX !![1, 0; 0, -1]

theorem IndepH'.comm_refEnvXh' {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {X : CMatrix (Ref k × TC.Env P.L (LA ⊕ LB))} (hX : IndepH' X) :
    X * refEnvXh' P k LA LB = refEnvXh' P k LA LB * X :=
  indepH'_comm_refQubitOp hX !![0, 1; 1, 0]

end IndepH'Lemmas

end QubitOps

namespace LCBackwardAux

theorem outRefOp_neg {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (O : CMatrix (Out × R)) :
    outRefOp P LA LB (-O) = -(outRefOp P LA LB O) := by
  rw [← neg_one_smul ℂ O, LCErrorTestsAux.outRefOp_smul, neg_one_smul]

end LCBackwardAux

section OutRefLiftLC

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

omit [Fintype LA] [Fintype LB] in
/-- `Z_{h'}` as an output-reference operator equals `Z_{h'}` lifted from `Ref k × Env`. -/
theorem outRefOp_refZh'_eq_lift :
    outRefOp P LA LB (refZh' k D) = lift P (refEnvZh' P k LA LB) :=
  outRefOp_one_kron P (refQubitOp k !![1, 0; 0, -1])

/-- Any test on `Ref k × Env` commuting with `X_{h'}` lifts to an operator commuting with
`X_h X_{h'}`. -/
theorem lift_mul_outRefOp_parityX (S : TC.Sectors k D)
    {X : CMatrix (Ref k × TC.Env P.L (LA ⊕ LB))}
    (hX : X * refEnvXh' P k LA LB = refEnvXh' P k LA LB * X) :
    lift P X * outRefOp P LA LB (parityX S) = outRefOp P LA LB (parityX S) * lift P X := by
  have hpar : parityX S =
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) ⊗ₖ (1 : CMatrix (Ref k))) *
        ((1 : CMatrix (Fin 2 × Fin D)) ⊗ₖ refQubitOp k !![0, 1; 1, 0]) := by
    simp only [parityX, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hpar, ← outRefOp_mul, outRefOp_one_kron P (refQubitOp k !![0, 1; 1, 0])]
  show lift P X * (outRefOp P LA LB (((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) ⊗ₖ 1) *
        lift P (refEnvXh' P k LA LB)) =
      (outRefOp P LA LB (((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) ⊗ₖ 1) *
        lift P (refEnvXh' P k LA LB)) * lift P X
  rw [← Matrix.mul_assoc, ← outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Xh) X,
    Matrix.mul_assoc, ← lift_mul, hX, lift_mul, ← Matrix.mul_assoc]

end OutRefLiftLC

/-! ### `BackwardData` and eq. `(backward)` (C13 + C11 + C7) -/

/-- **Backward-bound data** (LC §5.3 `BackwardData`, C13 + C7–C11; master plan R22): all data
and hypotheses needed to apply eq. `(backward)` to a protocol `P`, order `π`, family `fam` and
index set `𝒜` of variations. -/
structure BackwardData {k D : ℕ} (S : TC.Sectors k D)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool)
    (fam : Family D) (𝒜 : Type) [Fintype 𝒜] where
  /-- The variations: a measure-preserving flow on `fam.Θ` for each `α : 𝒜`. -/
  flow : 𝒜 → ℝ → fam.Θ → fam.Θ
  flow_mp : ∀ α z, MeasurePreserving (flow α z) fam.μ fam.μ
  flow_zero : ∀ α, flow α 0 = id
  flow_add : ∀ α z t, flow α (z + t) = flow α z ∘ flow α t
  continuous_flow : ∀ α, Continuous fun p : ℝ × fam.Θ => flow α p.1 p.2
  /-- The derivative of `fam.VA` along `flow α` at `t = 0`. -/
  dVA : 𝒜 → fam.Θ → Matrix (Fin D × fam.LA) (Fin D) ℂ
  /-- The derivative of `fam.VB` along `flow α` at `t = 0`. -/
  dVB : 𝒜 → fam.Θ → Matrix (Fin D × fam.LB) (Fin D) ℂ
  hasDerivAt_VA : ∀ α θ p y,
    HasDerivAt (fun t : ℝ => fam.VA (flow α t θ) p y) (dVA α θ p y) 0
  hasDerivAt_VB : ∀ α θ p y,
    HasDerivAt (fun t : ℝ => fam.VB (flow α t θ) p y) (dVB α θ p y) 0
  continuous_dVA : ∀ α, Continuous (dVA α)
  continuous_dVB : ∀ α, Continuous (dVB α)
  /-- Only the returning box `retBox π` varies along `flow α`. -/
  deriv_retOnly : ∀ α i θ, P.pattern i ≠ retBox π →
    slotOp P (Ref k) (dVA α θ) (dVB α θ) i = 0
  /-- **C13(ii)**: at every returning slot `i`, the derivative insertion is centered. -/
  deriv_centered : ∀ α i θ, P.pattern i = retBox π →
    CenteredIns P (fam.VA θ) (fam.VB θ) i (slotOp P (Ref k) (dVA α θ) (dVB α θ) i)
  /-- The unitary correction `C_π(θ)` on output ⊗ reference (D7). -/
  corr : fam.Θ → CMatrix ((Fin 2 × Fin D) × Ref k)
  corr_unitary : ∀ θ, corr θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ
  continuous_corr : Continuous corr
  /-- `C_π(θ)` acts on the output `Fin 2 × Fin D` only (`= T ⊗ 1_{Ref k}`). -/
  corr_outOnly : ∀ θ, ∃ T : CMatrix (Fin 2 × Fin D), corr θ = T ⊗ₖ (1 : CMatrix (Ref k))
  /-- The Hermitian generators `K_α` of the correction on output ⊗ reference (D9). -/
  gen : 𝒜 → CMatrix ((Fin 2 × Fin D) × Ref k)
  gen_isHermitian : ∀ α, (gen α).IsHermitian
  gen_comm_Zh : ∀ α, gen α * outZh S = outZh S * gen α
  /-- Each generator `K_α` acts on the output `Fin 2 × Fin D` only (`= T ⊗ 1_{Ref k}`). -/
  gen_outOnly : ∀ α, ∃ T : CMatrix (Fin 2 × Fin D), gen α = T ⊗ₖ (1 : CMatrix (Ref k))
  /-- The derivative of `C_π` along `flow α` at `t = 0`: `∂_α C_π = C_π (i Z_h K_α)`. -/
  hasDerivAt_corr : ∀ α θ i j,
    HasDerivAt (fun t : ℝ => corr (flow α t θ) i j)
      ((corr θ * (Complex.I • (outZh S * gen α))) i j) 0
  /-- **C7**: the ideal corrected output has no `-1` component of `X_h X_{h'}`. -/
  ideal_parity : ∀ θ,
    (corr θ * ((2⁻¹ : ℂ) • (1 - parityX S)) * (corr θ)ᴴ *
      idealOut (fam.isoA θ) (fam.isoB θ) (basisInput S π)).trace = 0
  /-- The slot-decomposed test coefficients `B_{α t}(θ)` on `Ref k × Env` (C13(i)). -/
  coeff : 𝒜 → Fin P.L → fam.Θ → CMatrix (Ref k × TC.Env P.L (fam.LA ⊕ fam.LB))
  herm : ∀ α t θ, (coeff α t θ).IsHermitian
  suppLE : ∀ α (t : Fin P.L) θ, SuppLE (t : ℕ) (coeff α t θ)
  centered : ∀ α t θ, CenteredTest P (fam.VA θ) (fam.VB θ) t (coeff α t θ)
  outOnly : ∀ α t θ, P.pattern t = retBox π → coeff α t θ = 0
  invariant : ∀ α t z θ, coeff α t (flow α z θ) = coeff α t θ
  continuous_coeff : ∀ α t, Continuous (coeff α t)
  comm_refZ : ∀ α t θ,
    coeff α t θ * refEnvZh' P k fam.LA fam.LB = refEnvZh' P k fam.LA fam.LB * coeff α t θ
  comm_refX : ∀ α t θ,
    coeff α t θ * refEnvXh' P k fam.LA fam.LB = refEnvXh' P k fam.LA fam.LB * coeff α t θ

namespace BackwardData

variable {k D : ℕ} {S : TC.Sectors k D}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  {fam : Family D} {𝒜 : Type} [Fintype 𝒜]
  (d : BackwardData S P π fam 𝒜)

/-- The summed coefficient `B_α(θ) = ∑_t B_{α t}(θ)` on `Ref k × Env`. -/
def Bcoeff (α : 𝒜) (θ : fam.Θ) : CMatrix (Ref k × TC.Env P.L (fam.LA ⊕ fam.LB)) :=
  ∑ t : Fin P.L, d.coeff α t θ

/-- The `LCResponse.ResponseSetting` built from `BackwardData` on `OmegaOut`. -/
def toResponseSetting :
    ResponseSetting (OmegaOut P (Ref k) fam.LA fam.LB) fam.Θ 𝒜 where
  μ := fam.μ
  prob := fam.prob
  v θ := final P (fam.VA θ) (fam.VB θ) (basisInput S π)
  C θ := outRefOp P fam.LA fam.LB (d.corr θ)
  C_unitary θ := LCErrorTestsAux.outRefOp_mem_unitaryGroup P (d.corr_unitary θ)
  flow := d.flow
  flow_mp := d.flow_mp
  flow_zero := d.flow_zero
  flow_add := d.flow_add
  continuous_flow := d.continuous_flow
  dv α θ := derivFinal P (fam.VA θ) (fam.VB θ) (d.dVA α θ) (d.dVB α θ) (basisInput S π)
  hasDerivAt_v α θ ω :=
    hasDerivAt_final_flow P (d.flow_zero α) (d.hasDerivAt_VA α θ) (d.hasDerivAt_VB α θ)
      (basisInput S π) ω
  K α := outRefOp P fam.LA fam.LB (d.gen α)
  Zh := outRefOp P fam.LA fam.LB (outZh S)
  Zh' := outRefOp P fam.LA fam.LB (refZh' k D)
  XX := outRefOp P fam.LA fam.LB (parityX S)
  hasDerivAt_C α θ ω ω' := by
    have h := hasDerivAt_outRefOp P (d.hasDerivAt_corr α θ) ω ω'
    rwa [← outRefOp_mul, LCErrorTestsAux.outRefOp_smul, ← outRefOp_mul] at h
  B α θ := lift P (d.Bcoeff α θ)
  B_isHermitian α θ := by
    show (lift P (d.Bcoeff α θ))ᴴ = lift P (d.Bcoeff α θ)
    rw [lift_conjTranspose, Bcoeff, Matrix.conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (d.herm α t θ).eq
  B_flow α z θ := by
    simp only [Bcoeff]
    congr 1
    exact Finset.sum_congr rfl fun t _ => d.invariant α t z θ
  continuous_v := fam.continuous_final P (basisInput S π)
  continuous_C := continuous_outRefOp P d.continuous_corr
  continuous_dv α :=
    continuous_derivFinal P fam.contA fam.contB (d.continuous_dVA α) (d.continuous_dVB α)
      (basisInput S π)
  continuous_B α := continuous_lift P (continuous_finsetSum _ fun t _ => d.continuous_coeff α t)
  Zh_isHermitian := by
    show (outRefOp P fam.LA fam.LB (outZh S))ᴴ = outRefOp P fam.LA fam.LB (outZh S)
    rw [outRefOp_conjTranspose, (outZh_isHermitian S).eq]
  Zh_mul_self := by
    rw [outRefOp_mul, outZh_mul_self, LCErrorTestsAux.outRefOp_one]
  Zh'_isHermitian := by
    show (outRefOp P fam.LA fam.LB (refZh' k D))ᴴ = outRefOp P fam.LA fam.LB (refZh' k D)
    rw [outRefOp_conjTranspose, (refZh'_isHermitian k D).eq]
  Zh'_mul_self := by
    rw [outRefOp_mul, refZh'_mul_self, LCErrorTestsAux.outRefOp_one]
  XX_isHermitian := by
    show (outRefOp P fam.LA fam.LB (parityX S))ᴴ = outRefOp P fam.LA fam.LB (parityX S)
    rw [outRefOp_conjTranspose, (parityX_isHermitian S).eq]
  XX_mul_self := by
    rw [outRefOp_mul, parityX_mul_self, LCErrorTestsAux.outRefOp_one]
  K_isHermitian α := by
    show (outRefOp P fam.LA fam.LB (d.gen α))ᴴ = outRefOp P fam.LA fam.LB (d.gen α)
    rw [outRefOp_conjTranspose, (d.gen_isHermitian α).eq]
  K_comm_Zh α := by
    rw [outRefOp_mul, outRefOp_mul, d.gen_comm_Zh α]
  Zh_comm_Zh' := by
    rw [outRefOp_mul, outRefOp_mul, outZh_comm_refZh' S]
  Zh'_anticomm_XX := by
    rw [outRefOp_mul, outRefOp_mul, refZh'_anticomm_parityX S, LCBackwardAux.outRefOp_neg]
  Zh'_comm_C θ := by
    obtain ⟨T, hT⟩ := d.corr_outOnly θ
    simp only [outRefOp_mul, hT, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  B_comm_C α θ := by
    obtain ⟨T, hT⟩ := d.corr_outOnly θ
    rw [hT, ← outRefOp_kron_one_mul_lift P T (d.Bcoeff α θ)]
  B_comm_Zh α θ :=
    (outRefOp_kron_one_mul_lift P ((1 : CMatrix (Fin 2)) ⊗ₖ S.Zh) (d.Bcoeff α θ)).symm
  B_comm_Zh' α θ := by
    rw [outRefOp_refZh'_eq_lift P, ← lift_mul, ← lift_mul, Bcoeff, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => d.comm_refZ α t θ
  B_comm_XX α θ := by
    refine lift_mul_outRefOp_parityX P S ?_
    rw [Bcoeff, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => d.comm_refX α t θ
  B_comm_K α θ := by
    obtain ⟨T, hT⟩ := d.gen_outOnly α
    rw [hT, ← outRefOp_kron_one_mul_lift P T (d.Bcoeff α θ)]

/-- The purified output `v_π(θ)` on the basis-control input. -/
abbrev v (θ : fam.Θ) : OmegaOut P (Ref k) fam.LA fam.LB → ℂ := d.toResponseSetting.v θ

/-- The corrected purified output `w_π(θ) = (C_π(θ) ⊗ 1)ᴴ v_π(θ)`. -/
abbrev w (θ : fam.Θ) : OmegaOut P (Ref k) fam.LA fam.LB → ℂ := d.toResponseSetting.w θ

/-- The weighted derivative `𝒟 v_π(θ) = ∑_α B_α(θ) ∂_α v_π(θ)`. -/
abbrev Dv (θ : fam.Θ) : OmegaOut P (Ref k) fam.LA fam.LB → ℂ := d.toResponseSetting.Dv θ

/-- The output test `M(θ) = ∑_α K_α B_α(θ)`. -/
abbrev Mtest (θ : fam.Θ) : CMatrix (OmegaOut P (Ref k) fam.LA fam.LB) :=
  d.toResponseSetting.Mtest θ

/-- `Σ = Z_h Z_{h'}` in `toResponseSetting` equals `outRefOp (parityZ S)`. -/
theorem Sig_eq : d.toResponseSetting.Sig = outRefOp P fam.LA fam.LB (parityZ S) := by
  show outRefOp P fam.LA fam.LB (outZh S) * outRefOp P fam.LA fam.LB (refZh' k D) =
    outRefOp P fam.LA fam.LB (parityZ S)
  rw [outRefOp_mul, outZh_mul_refZh' S]

/-- `M(θ)` is Hermitian (used by `TCRegimeLow.sigma_insert`). -/
theorem Mtest_isHermitian (θ : fam.Θ) : (d.Mtest θ).IsHermitian := by
  show (∑ α, d.toResponseSetting.K α * d.toResponseSetting.B α θ)ᴴ =
    ∑ α, d.toResponseSetting.K α * d.toResponseSetting.B α θ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_mul, (d.toResponseSetting.B_isHermitian α θ).eq,
    (d.toResponseSetting.K_isHermitian α).eq, d.toResponseSetting.B_comm_K α θ]

/-- `Σ = Z_h Z_{h'}` commutes with `M(θ)` (used by `TCRegimeLow.sigma_insert`). -/
theorem parityZ_comm_Mtest (θ : fam.Θ) :
    outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ =
      d.Mtest θ * outRefOp P fam.LA fam.LB (parityZ S) := by
  rw [← d.Sig_eq]
  show (d.toResponseSetting.Zh * d.toResponseSetting.Zh') *
        (∑ α, d.toResponseSetting.K α * d.toResponseSetting.B α θ) =
      (∑ α, d.toResponseSetting.K α * d.toResponseSetting.B α θ) *
        (d.toResponseSetting.Zh * d.toResponseSetting.Zh')
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hKZh' : d.toResponseSetting.Zh' * d.toResponseSetting.K α =
      d.toResponseSetting.K α * d.toResponseSetting.Zh' := by
    obtain ⟨T, hT⟩ := d.gen_outOnly α
    show outRefOp P fam.LA fam.LB (refZh' k D) * outRefOp P fam.LA fam.LB (d.gen α) =
      outRefOp P fam.LA fam.LB (d.gen α) * outRefOp P fam.LA fam.LB (refZh' k D)
    simp only [outRefOp_mul, hT, refZh', ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  calc (d.toResponseSetting.Zh * d.toResponseSetting.Zh') *
          (d.toResponseSetting.K α * d.toResponseSetting.B α θ)
      = d.toResponseSetting.Zh * (d.toResponseSetting.Zh' * d.toResponseSetting.K α) *
          d.toResponseSetting.B α θ := by simp only [Matrix.mul_assoc]
    _ = (d.toResponseSetting.Zh * d.toResponseSetting.K α) *
          (d.toResponseSetting.Zh' * d.toResponseSetting.B α θ) := by
          rw [hKZh']; simp only [Matrix.mul_assoc]
    _ = d.toResponseSetting.K α * (d.toResponseSetting.Zh * d.toResponseSetting.B α θ) *
          d.toResponseSetting.Zh' := by
          rw [← d.toResponseSetting.K_comm_Zh α, ← d.toResponseSetting.B_comm_Zh' α θ]
          simp only [Matrix.mul_assoc]
    _ = (d.toResponseSetting.K α * d.toResponseSetting.B α θ) *
          (d.toResponseSetting.Zh * d.toResponseSetting.Zh') := by
          rw [← d.toResponseSetting.B_comm_Zh α θ]; simp only [Matrix.mul_assoc]

/-- **C13, vanishing of the circuit term**: `⟨v_π(θ) | Z_{h'} 𝒟 v_π(θ)⟩ = 0` for every hidden
parameter `θ`. -/
theorem circuit_term_zero (θ : fam.Θ) :
    star (d.v θ) ⬝ᵥ (outRefOp P fam.LA fam.LB (refZh' k D) *ᵥ d.Dv θ) = 0 := by
  show star (final P (fam.VA θ) (fam.VB θ) (basisInput S π)) ⬝ᵥ
      (outRefOp P fam.LA fam.LB (refZh' k D) *ᵥ
        ∑ α, lift P (d.Bcoeff α θ) *ᵥ
          derivFinal P (fam.VA θ) (fam.VB θ) (d.dVA α θ) (d.dVB α θ) (basisInput S π)) = 0
  rw [outRefOp_refZh'_eq_lift P, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  exact circuit_term_zero_gen P (fam.VA θ) (fam.VB θ) (d.dVA α θ) (d.dVB α θ)
    (fam.isoA θ) (fam.isoB θ) (suppLT_zero_kron_one P (refQubitOp k !![1, 0; 0, -1]))
    (retBox π) (fun t => d.coeff α t θ) (fun t => d.suppLE α t θ) (fun t => d.centered α t θ)
    (fun t => d.outOnly α t θ) (fun i => d.deriv_retOnly α i θ)
    (fun i => d.deriv_centered α i θ) (basisInput S π)

/-- **Eq. `(backward)` (C13 + C11)** from a pointwise bound `‖P_- w_π(θ)‖² ≤ ε`. -/
theorem backward_bound_of_minus {ε : ℝ}
    (hε : ∀ θ, ∑ ω, ‖(d.toResponseSetting.Pminus *ᵥ d.w θ) ω‖ ^ 2 ≤ ε) :
    ‖∫ θ, star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)
        ∂fam.μ‖ ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) := by
  rw [← d.Sig_eq]
  exact d.toResponseSetting.response_bound_of_circuit_zero d.circuit_term_zero hε

/-- **Eq. `(backward)` (C13 + C11 + C7)**: for any protocol with `P.ErrLE ε`,
`|E ⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)`. -/
theorem backward_bound [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) :
    ‖∫ θ, star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)
        ∂fam.μ‖ ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) :=
  d.backward_bound_of_minus fun θ =>
    minus_part_le S hP π (fam.isoA θ) (fam.isoB θ) (d.corr θ) (d.corr_unitary θ)
      (d.ideal_parity θ)

/-- Real-part form of `backward_bound`:
`|E Re ⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)`. -/
theorem backward_bound_re [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) :
    |∫ θ, (star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)).re
        ∂fam.μ| ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) := by
  have hc : Continuous fun θ =>
      star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ) :=
    d.toResponseSetting.continuous_w.star.dotProduct
      ((continuous_const.matrix_mul d.toResponseSetting.continuous_Mtest).matrix_mulVec
        d.toResponseSetting.continuous_w)
  have hint := integrable_compact_of_continuous fam.μ hc
  have hre : ∫ θ, (star (d.w θ) ⬝ᵥ
        ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)).re ∂fam.μ =
      (∫ θ, star (d.w θ) ⬝ᵥ
        ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ) ∂fam.μ).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (d.backward_bound hP)

/-- Real-part form of `backward_bound_of_minus`: from a pointwise bound `‖P_- w_π(θ)‖² ≤ ε`,
`|E Re ⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)`. -/
theorem backward_bound_re_of_minus {ε : ℝ}
    (hε : ∀ θ, ∑ ω, ‖(d.toResponseSetting.Pminus *ᵥ d.w θ) ω‖ ^ 2 ≤ ε) :
    |∫ θ, (star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)).re
        ∂fam.μ| ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) := by
  have hc : Continuous fun θ =>
      star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ) :=
    d.toResponseSetting.continuous_w.star.dotProduct
      ((continuous_const.matrix_mul d.toResponseSetting.continuous_Mtest).matrix_mulVec
        d.toResponseSetting.continuous_w)
  have hint := integrable_compact_of_continuous fam.μ hc
  have hre : ∫ θ, (star (d.w θ) ⬝ᵥ
        ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)).re ∂fam.μ =
      (∫ θ, star (d.w θ) ⬝ᵥ
        ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ) ∂fam.μ).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (d.backward_bound_of_minus hε)

/-- **Eq. `(backward)` (family-local)**: same as `backward_bound`, requiring `P.error ≤ ε` only on
the members of `fam` (`fam.ErrOn P ε`). -/
theorem backward_bound_of_error [NeZero D] {ε : ℝ} (hP : fam.ErrOn P ε) :
    ‖∫ θ, star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)
        ∂fam.μ‖ ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) :=
  d.backward_bound_of_minus fun θ =>
    minus_part_le_of_error S π (fam.isoA θ) (fam.isoB θ) (hP θ) (d.corr θ) (d.corr_unitary θ)
      (d.ideal_parity θ)

/-- Real-part form of `backward_bound_of_error`:
`|E Re ⟨w_π | Σ M | w_π⟩| ≤ 2 √ε (‖𝒟 v_π‖₂ + ‖M w_π‖₂)` from `fam.ErrOn P ε`. -/
theorem backward_bound_re_of_error [NeZero D] {ε : ℝ} (hP : fam.ErrOn P ε) :
    |∫ θ, (star (d.w θ) ⬝ᵥ ((outRefOp P fam.LA fam.LB (parityZ S) * d.Mtest θ) *ᵥ d.w θ)).re
        ∂fam.μ| ≤
      2 * Real.sqrt ε * (L2 fam.μ d.Dv + L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ)) :=
  d.backward_bound_re_of_minus fun θ =>
    minus_part_le_of_error S π (fam.isoA θ) (fam.isoB θ) (hP θ) (d.corr θ) (d.corr_unitary θ)
      (d.ideal_parity θ)

/-! ### Real scaling of `BackwardData` -/

/-- Scale the coefficients `coeff` by a real constant `c` (used by `TCRegimeLow` / `LCLemma4`
to divide a Regime-1 `LowTest` by `p`). -/
def smul (c : ℝ) : BackwardData S P π fam 𝒜 :=
  { d with
    coeff := fun α t θ => (c : ℂ) • d.coeff α t θ
    herm := fun α t θ => by
      show ((c : ℂ) • d.coeff α t θ)ᴴ = (c : ℂ) • d.coeff α t θ
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (d.herm α t θ).eq]
    suppLE := fun α t θ => (d.suppLE α t θ).smul (c : ℂ)
    centered := fun α t θ => (d.centered α t θ).smul (c : ℂ)
    outOnly := fun α t θ ht => by rw [d.outOnly α t θ ht, smul_zero]
    invariant := fun α t z θ => by rw [d.invariant α t z θ]
    continuous_coeff := fun α t => continuous_const.smul (d.continuous_coeff α t)
    comm_refZ := fun α t θ => by rw [Matrix.smul_mul, Matrix.mul_smul, d.comm_refZ α t θ]
    comm_refX := fun α t θ => by rw [Matrix.smul_mul, Matrix.mul_smul, d.comm_refX α t θ] }

@[simp] theorem smul_v (c : ℝ) : (d.smul c).v = d.v := rfl
@[simp] theorem smul_w (c : ℝ) : (d.smul c).w = d.w := rfl

theorem smul_Bcoeff (c : ℝ) (α : 𝒜) (θ : fam.Θ) :
    (d.smul c).Bcoeff α θ = (c : ℂ) • d.Bcoeff α θ := by
  simp only [Bcoeff, smul, Finset.smul_sum]

theorem smul_Dv (c : ℝ) (θ : fam.Θ) : (d.smul c).Dv θ = (c : ℂ) • d.Dv θ := by
  show ∑ α, lift P ((d.smul c).Bcoeff α θ) *ᵥ
        derivFinal P (fam.VA θ) (fam.VB θ) (d.dVA α θ) (d.dVB α θ) (basisInput S π) =
      (c : ℂ) • ∑ α, lift P (d.Bcoeff α θ) *ᵥ
        derivFinal P (fam.VA θ) (fam.VB θ) (d.dVA α θ) (d.dVB α θ) (basisInput S π)
  simp only [smul_Bcoeff, lift_smul, Matrix.smul_mulVec, Finset.smul_sum]

theorem smul_Mtest (c : ℝ) (θ : fam.Θ) : (d.smul c).Mtest θ = (c : ℂ) • d.Mtest θ := by
  show ∑ α, outRefOp P fam.LA fam.LB (d.gen α) * lift P ((d.smul c).Bcoeff α θ) =
      (c : ℂ) • ∑ α, outRefOp P fam.LA fam.LB (d.gen α) * lift P (d.Bcoeff α θ)
  simp only [smul_Bcoeff, lift_smul, Matrix.mul_smul, Finset.smul_sum]

theorem L2_smul_Dv (c : ℝ) : L2 fam.μ (d.smul c).Dv = |c| * L2 fam.μ d.Dv := by
  have h : (d.smul c).Dv = fun θ => (c : ℂ) • d.Dv θ := funext (d.smul_Dv c)
  rw [h, L2_smul, Complex.norm_real, Real.norm_eq_abs]

theorem L2_smul_Mtest_w (c : ℝ) :
    L2 fam.μ (fun θ => (d.smul c).Mtest θ *ᵥ (d.smul c).w θ) =
      |c| * L2 fam.μ (fun θ => d.Mtest θ *ᵥ d.w θ) := by
  have h : (fun θ => (d.smul c).Mtest θ *ᵥ (d.smul c).w θ) =
      fun θ => (c : ℂ) • (d.Mtest θ *ᵥ d.w θ) := by
    funext θ
    rw [smul_Mtest, smul_w, Matrix.smul_mulVec]
  rw [h, L2_smul, Complex.norm_real, Real.norm_eq_abs]

end BackwardData

end

end Indefinite.LC
