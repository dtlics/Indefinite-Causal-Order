import Indefinite.LCPauli

/-!
# Bell vectors, the Bell projector and the private wire on the data register (`LCBellA`)

First, self-contained part of `LCBell` (consumers import `Indefinite.LCBell` only).  It holds
the identities on a generic finite register `ι`; `LCBell` assembles the private wire on the
target space `Fin D` from the sectors of `TCSectors`.

**Paper.** Section 3, `sec:paths`: the boxes of `eq:private` (outward `|x⟩ ↦ |x⟩_u |Φ_n⟩_{vO}`,
return `|x⟩ ↦ |x⟩_v |Φ_n⟩_{uO}`, the environment registers `u, v` exchanging roles), the Bell
pairs of Figure `records`, and "its fresh half is maximally mixed and independent of earlier
registers"; `sec:causal`: the Bell tests `Φ_{F u}` and their expansion `eq:paulis`.
Appendix B, `app:variation`: `eq:pad` (exchanging the two environment registers transposes the
block between the paths up to the scale `1/n`).

**Plan.** Tier C outline 5.2 (row `LCBell`) and R7; lower-bound outline D2 (Bell
objects), D3 (the private wire), C1 with its proof in 2.B (cross block, Bell-transfer form,
compression), (L3) of 2.B (traceless fresh half), E6, and 5.2 (`LCBell`).  The Pauli expansions
of the Bell projector (claims C5.1–C5.3) are `bell_expansion`, `bell_sub_eq_pauli_sum` and
`bell_sub_eq_pauli_sum'` of `LCPauli`, where `bellProj` is defined.  The matrix-level identities
that `TCRegisterOps` lifts to registers (`bell_transfer`, `avAt_bell`, `ptAt_bell` of
lower-bound appendix outline 5.1 `LAppRegisterOps`) are `bellProj_mul_kronecker_one`,
`kronecker_one_mul_bellProj`, `partialTraceA_bellProj`, `partialTraceB_bellProj`,
`partialTransposeA_bellProj` and `partialTransposeB_bellProj`, with `swapMatrix`.

## Conventions

* `bellVec ι : ι × ι → ℂ` is `|Φ⟩ = (card ι)^{-1/2} ∑_i |i i⟩`.  `bellProj ι = |Φ⟩⟨Φ|` is the
  projector of `LCPauli` (not redefined here; `vecMulVec_bellVec`).  For the data register
  `ι = Dat k` (`= Bits k`), `card ι = n = 2^k`.
* Vectors are functions `α → ℂ`; `⟨φ|A|ψ⟩` is `star φ ⬝ᵥ (A *ᵥ ψ)`.
* Every identity holds for every finite `ι`, the empty type included, except the two
  normalisations `‖Φ‖ = 1` and `Tr Φ = 1`, which assume `[Nonempty ι]`.
* The private wire on the data register (D3, LApp Def A.1) is a pair of operators
  `ι → ι × (ι × ι)`, the output `O` first and the environment `(u, v)` second (the convention of
  `TCKraus`: `krausOf V (u, v)` is the Kraus operator with label `(u, v)`):
  * `wireOut ι`, the outward branch `|x⟩ ↦ |x⟩_u |Φ⟩_{vO}` (Kraus operators `n^{-1/2} |v⟩⟨u|`);
  * `wireRet ι`, the return branch `|x⟩ ↦ |x⟩_v |Φ⟩_{uO}` (Kraus operators `n^{-1/2} |u⟩⟨v|`).

  The input is stored in `u` (outward) or `v` (return); the other register and the output form a
  fresh Bell pair.

## Main statements

* `bell_transfer` (`(L ⊗ 1)|Φ⟩ = (1 ⊗ Lᵀ)|Φ⟩`, E6), `bell_expect_kronecker`
  (`⟨Φ|X ⊗ Y|Φ⟩ = Tr (X Yᵀ)/n`) and `bell_expect` (`⟨Φ|X ⊗ 1|Φ⟩ = av X`);
* the projector: `vecMulVec_bellVec`, `bellProj_mul_self`, `trace_bellProj`, the operator forms
  of Bell transfer, its partial traces (`I/n`) and partial transposes (`Swap/n`);
* the wire: `wireOut_isometry`, `wireOut_transfer` (C1, Bell-transfer form
  `(L_O ⊗ 1) V_out = (1 ⊗ Lᵀ_v) V_out`), `wireOut_compression` (C1,
  `V_outᴴ (1_O ⊗ X_{uv}) V_out = n⁻¹ Tr_v X`), `wireOut_fresh` ((L3): the fresh half is maximally
  mixed), `wire_cross_data` (C1 / `eq:pad`: the block between the paths becomes `ρᵀ/n`),
  `wireOut_diag` (within a path the data are completely depolarised), and the same for
  `wireRet`.

## Proof route

Everything is an entrywise computation: `ext`, then `Matrix.mul_apply`, `Matrix.mulVec`,
`dotProduct`, `Matrix.kroneckerMap_apply`, `Fintype.sum_prod_type`, `Finset.sum_ite_eq` and
`Finset.sum_ite_eq'`; the scalar is handled by `LCBellAAux.inv_sqrt_card_mul_self`
(`((card ι)^{-1/2})² = (card ι)⁻¹`, also for `card ι = 0`).  A goal `ext x y` over `ι × ι` (or
`ι`) provides an element of `ι`, hence `card ι ≠ 0` when it is needed.  The fresh-half lemmas
follow from the compressions and `QIT.partialTraceB_kronecker`, `QIT.partialTraceA_kronecker`.
Private helpers go in the namespace `Indefinite.LC.LCBellAAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix

namespace Indefinite.LC
noncomputable section

namespace LCBellAAux

/-- `(√x)⁻¹ (√x)⁻¹ = x⁻¹` in `ℂ` for `x ≥ 0` (also for `x = 0`). -/
theorem ofReal_inv_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹ = (x : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The squared Bell normalisation: `((card ι)^{-1/2})² = (card ι)⁻¹`. -/
theorem inv_sqrt_card_mul_self (ι : Type*) [Fintype ι] :
    (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ =
      (Fintype.card ι : ℂ)⁻¹ := by
  rw [ofReal_inv_sqrt_mul_self (Nat.cast_nonneg (Fintype.card ι)), Complex.ofReal_natCast]

/-- Complex conjugation fixes real numbers. -/
theorem star_ofReal' (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  first
  | exact Complex.conj_ofReal x
  | simp [Complex.star_def]

/-- The Bell amplitude `(√x)⁻¹` is real. -/
theorem star_inv_sqrt (x : ℝ) : star ((Real.sqrt x : ℂ)⁻¹) = (Real.sqrt x : ℂ)⁻¹ := by
  rw [star_inv₀, star_ofReal']

/-- A finite type with an element has a nonzero cardinality in `ℂ`. -/
theorem card_ne_zero_of {α : Type*} [Fintype α] (x : α) : (Fintype.card α : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨x⟩).ne'

end LCBellAAux

/-! ### The Bell vector (D2, E6) -/

section BellVector

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Bell vector `|Φ⟩ = (card ι)^{-1/2} ∑_i |i i⟩` on `ι × ι`. -/
def bellVec : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0

/-- The swap `|i j⟩ ↦ |j i⟩` on `ι × ι`. -/
def swapMatrix : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

variable {ι}

theorem bellVec_apply (i j : ι) :
    bellVec ι (i, j) = if i = j then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0 :=
  rfl

namespace LCBellAAux

/-- `(M |Φ⟩)_p = ∑_x M_{p, (x, x)} (card ι)^{-1/2}`. -/
theorem mulVec_bellVec_apply {α : Type*} (M : Matrix α (ι × ι) ℂ) (p : α) :
    (M *ᵥ bellVec ι) p = ∑ x, M p (x, x) * (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bellVec_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `|Φ⟩ ⬝ᵥ w = ∑_x (card ι)^{-1/2} w_{(x, x)}`. -/
theorem bellVec_dotProduct (w : ι × ι → ℂ) :
    bellVec ι ⬝ᵥ w = ∑ x, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * w (x, x) := by
  simp only [dotProduct, Fintype.sum_prod_type, bellVec_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

end LCBellAAux

/-- The entries of `|Φ⟩` are real. -/
@[simp]
theorem star_bellVec : star (bellVec ι) = bellVec ι := by
  funext p
  obtain ⟨i, j⟩ := p
  rw [Pi.star_apply, bellVec_apply]
  split_ifs
  · exact LCBellAAux.star_inv_sqrt _
  · rw [star_zero]

/-- The entries of `|Φ⟩⟨Φ|`: `Φ_p conj(Φ_q) = [p₁ = p₂] [q₁ = q₂] / card ι`. -/
theorem bellVec_mul_star (p q : ι × ι) :
    bellVec ι p * star (bellVec ι q) =
      if p.1 = p.2 ∧ q.1 = q.2 then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [bellVec_apply, bellVec_apply]
  by_cases hp : a = b
  · by_cases hq : c = d
    · rw [if_pos hp, if_pos hq,
        if_pos (show (a, b).1 = (a, b).2 ∧ (c, d).1 = (c, d).2 from ⟨hp, hq⟩),
        LCBellAAux.star_inv_sqrt, LCBellAAux.inv_sqrt_card_mul_self]
    · rw [if_neg hq,
        if_neg (show ¬((a, b).1 = (a, b).2 ∧ (c, d).1 = (c, d).2) from fun h => hq h.2),
        star_zero, mul_zero]
  · rw [if_neg hp,
      if_neg (show ¬((a, b).1 = (a, b).2 ∧ (c, d).1 = (c, d).2) from fun h => hp h.1),
      zero_mul]

/-- `|Φ⟩⟨Φ|` is the Bell projector `bellProj ι` of `LCPauli`. -/
theorem vecMulVec_bellVec : vecMulVec (bellVec ι) (star (bellVec ι)) = bellProj ι := by
  ext p q
  rw [Matrix.vecMulVec_apply, Pi.star_apply, bellVec_mul_star, bellProj_apply]

/-- `‖Φ‖ = 1` (for a nonempty register). -/
theorem star_bellVec_dotProduct [Nonempty ι] : star (bellVec ι) ⬝ᵥ bellVec ι = 1 := by
  rw [star_bellVec, LCBellAAux.bellVec_dotProduct]
  simp only [bellVec_apply, eq_self_iff_true, if_true, LCBellAAux.inv_sqrt_card_mul_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Bell transfer (E6, used everywhere in `sec:paths` and `app:force`):
`(L ⊗ 1)|Φ⟩ = (1 ⊗ Lᵀ)|Φ⟩`, because `∑_v L|v⟩ ⊗ |v⟩ = ∑_v |v⟩ ⊗ Lᵀ|v⟩`. -/
theorem bell_transfer (L : Matrix ι ι ℂ) :
    (L ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ bellVec ι = ((1 : Matrix ι ι ℂ) ⊗ₖ Lᵀ) *ᵥ bellVec ι := by
  funext p
  obtain ⟨a, b⟩ := p
  rw [LCBellAAux.mulVec_bellVec_apply, LCBellAAux.mulVec_bellVec_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
    ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Bell transfer from the second factor: `(1 ⊗ L)|Φ⟩ = (Lᵀ ⊗ 1)|Φ⟩`. -/
theorem bell_transfer' (L : Matrix ι ι ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ L) *ᵥ bellVec ι = (Lᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ bellVec ι := by
  rw [bell_transfer Lᵀ, transpose_transpose]

/-- `⟨Φ| X ⊗ Y |Φ⟩ = Tr (X Yᵀ) / card ι`. -/
theorem bell_expect_kronecker (X Y : Matrix ι ι ℂ) :
    star (bellVec ι) ⬝ᵥ ((X ⊗ₖ Y) *ᵥ bellVec ι) = (X * Yᵀ).trace / Fintype.card ι := by
  rw [star_bellVec, LCBellAAux.bellVec_dotProduct]
  simp only [LCBellAAux.mulVec_bellVec_apply, Matrix.kroneckerMap_apply]
  rw [div_eq_mul_inv, ← LCBellAAux.inv_sqrt_card_mul_self ι, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply]
  ring

/-- E6: `⟨Φ| X ⊗ 1 |Φ⟩ = Tr X / card ι = av X`. -/
theorem bell_expect (X : Matrix ι ι ℂ) :
    star (bellVec ι) ⬝ᵥ ((X ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ bellVec ι) =
      X.trace / Fintype.card ι := by
  rw [bell_expect_kronecker, transpose_one, Matrix.mul_one]

/-- `⟨Φ| 1 ⊗ X |Φ⟩ = Tr X / card ι = av X`. -/
theorem bell_expect' (X : Matrix ι ι ℂ) :
    star (bellVec ι) ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ X) *ᵥ bellVec ι) =
      X.trace / Fintype.card ι := by
  rw [bell_expect_kronecker, Matrix.one_mul, Matrix.trace_transpose]

end BellVector

/-! ### The Bell projector -/

section BellProjector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LCBellAAux

/-- Rows of `Φ M`: `(Φ M)_{x, y} = [x₁ = x₂] (card ι)⁻¹ ∑_i M_{(i, i), y}`. -/
theorem bellProj_mul_apply {α : Type*} (M : Matrix (ι × ι) α ℂ) (x : ι × ι) (y : α) :
    (bellProj ι * M) x y =
      if x.1 = x.2 then (Fintype.card ι : ℂ)⁻¹ * ∑ i, M (i, i) y else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hx : x.1 = x.2
  · simp only [bellProj_apply, hx, eq_self_iff_true, true_and, if_true, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum]
  · simp only [bellProj_apply, hx, false_and, if_false, zero_mul, Finset.sum_const_zero]

/-- Columns of `M Φ`: `(M Φ)_{x, y} = [y₁ = y₂] (∑_i M_{x, (i, i)}) (card ι)⁻¹`. -/
theorem mul_bellProj_apply {α : Type*} (M : Matrix α (ι × ι) ℂ) (x : α) (y : ι × ι) :
    (M * bellProj ι) x y =
      if y.1 = y.2 then (∑ i, M x (i, i)) * (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hy : y.1 = y.2
  · simp only [bellProj_apply, hy, eq_self_iff_true, and_true, if_true, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_mul]
  · simp only [bellProj_apply, hy, and_false, if_false, mul_zero, Finset.sum_const_zero]

end LCBellAAux

theorem bellProj_isHermitian : (bellProj ι).IsHermitian := by
  show (bellProj ι)ᴴ = bellProj ι
  ext x y
  rw [Matrix.conjTranspose_apply, bellProj_apply, bellProj_apply]
  by_cases h : y.1 = y.2 ∧ x.1 = x.2
  · rw [if_pos h, if_pos (show x.1 = x.2 ∧ y.1 = y.2 from ⟨h.2, h.1⟩), star_inv₀, star_natCast]
  · rw [if_neg h, if_neg (show ¬(x.1 = x.2 ∧ y.1 = y.2) from fun hh => h ⟨hh.2, hh.1⟩),
      star_zero]

/-- `Φ` is a projector: `Φ² = Φ`. -/
theorem bellProj_mul_self : bellProj ι * bellProj ι = bellProj ι := by
  ext x y
  have hc := LCBellAAux.card_ne_zero_of x.1
  rw [LCBellAAux.bellProj_mul_apply]
  simp only [bellProj_apply, eq_self_iff_true, true_and, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  by_cases hx : x.1 = x.2
  · by_cases hy : y.1 = y.2
    · rw [if_pos hx, if_pos hy, if_pos (show x.1 = x.2 ∧ y.1 = y.2 from ⟨hx, hy⟩),
        mul_inv_cancel₀ hc, mul_one]
    · rw [if_pos hx, if_neg hy, if_neg (show ¬(x.1 = x.2 ∧ y.1 = y.2) from fun h => hy h.2),
        mul_zero, mul_zero]
  · rw [if_neg hx, if_neg (show ¬(x.1 = x.2 ∧ y.1 = y.2) from fun h => hx h.1)]

/-- `Tr Φ = 1` (for a nonempty register). -/
theorem trace_bellProj [Nonempty ι] : (bellProj ι).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, bellProj_apply, and_self, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Bell transfer for the projector, on the right: `Φ (A ⊗ 1) = Φ (1 ⊗ Aᵀ)` (the matrix form of
`TCRegisterOps`' `bell_transfer : bellAt a b * op1 a A = bellAt a b * op1 b Aᵀ`). -/
theorem bellProj_mul_kronecker_one (A : Matrix ι ι ℂ) :
    bellProj ι * (A ⊗ₖ (1 : Matrix ι ι ℂ)) = bellProj ι * ((1 : Matrix ι ι ℂ) ⊗ₖ Aᵀ) := by
  ext x y
  obtain ⟨y1, y2⟩ := y
  rw [LCBellAAux.bellProj_mul_apply, LCBellAAux.bellProj_mul_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
    ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Bell transfer for the projector, on the left: `(A ⊗ 1) Φ = (1 ⊗ Aᵀ) Φ`. -/
theorem kronecker_one_mul_bellProj (A : Matrix ι ι ℂ) :
    (A ⊗ₖ (1 : Matrix ι ι ℂ)) * bellProj ι = ((1 : Matrix ι ι ℂ) ⊗ₖ Aᵀ) * bellProj ι := by
  ext x y
  obtain ⟨x1, x2⟩ := x
  rw [LCBellAAux.mul_bellProj_apply, LCBellAAux.mul_bellProj_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
    ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Each half of a Bell pair is maximally mixed: `Tr_A Φ = I / card ι`. -/
theorem partialTraceA_bellProj :
    QIT.partialTraceA (bellProj ι) = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext j j'
  simp only [QIT.partialTraceA, bellProj_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases h : j = j'
  · subst h
    simp only [and_self, eq_self_iff_true, if_true, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun i _ =>
      if_neg (show ¬(i = j ∧ i = j') from fun hh => h (hh.1.symm.trans hh.2))

/-- `Tr_B Φ = I / card ι`. -/
theorem partialTraceB_bellProj :
    QIT.partialTraceB (bellProj ι) = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext i i'
  simp only [QIT.partialTraceB, bellProj_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases h : i = i'
  · subst h
    simp only [and_self, eq_self_iff_true, if_true, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j _ =>
      if_neg (show ¬(i = j ∧ i' = j) from fun hh => h (hh.1.trans hh.2.symm))

/-- The partial transpose of the Bell projector is the scaled swap: `Φ^{T_A} = Swap / card ι`
(the matrix form of `TCRegisterOps`' `ptAt_bell`). -/
theorem partialTransposeA_bellProj :
    QIT.partialTransposeA (bellProj ι) = (Fintype.card ι : ℂ)⁻¹ • swapMatrix ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [QIT.partialTransposeA_apply, bellProj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [swapMatrix, Matrix.of_apply]
  by_cases h : i' = j ∧ i = j'
  · rw [if_pos h, if_pos (show i = j' ∧ j = i' from ⟨h.2, h.1.symm⟩), mul_one]
  · rw [if_neg h, if_neg (show ¬(i = j' ∧ j = i') from fun hh => h ⟨hh.2.symm, hh.1⟩),
      mul_zero]

/-- `Φ^{T_B} = Swap / card ι`. -/
theorem partialTransposeB_bellProj :
    QIT.partialTransposeB (bellProj ι) = (Fintype.card ι : ℂ)⁻¹ • swapMatrix ι := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [QIT.partialTransposeB_apply, bellProj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [swapMatrix, Matrix.of_apply]
  by_cases h : i = j' ∧ i' = j
  · rw [if_pos h, if_pos (show i = j' ∧ j = i' from ⟨h.1, h.2.symm⟩), mul_one]
  · rw [if_neg h, if_neg (show ¬(i = j' ∧ j = i') from fun hh => h ⟨hh.1, hh.2.symm⟩),
      mul_zero]

omit [Fintype ι] in
theorem swapMatrix_apply (x y : ι × ι) :
    swapMatrix ι x y = if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0 :=
  rfl

namespace LCBellAAux

/-- `(Swap M)_{x, y} = M_{(x₂, x₁), y}`. -/
theorem swapMatrix_mul_apply {α : Type*} (M : Matrix (ι × ι) α ℂ) (x : ι × ι) (y : α) :
    (swapMatrix ι * M) x y = M (x.2, x.1) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x.2, x.1)]
  · rw [swapMatrix_apply,
      if_pos (show x.1 = (x.2, x.1).2 ∧ x.2 = (x.2, x.1).1 from ⟨rfl, rfl⟩), one_mul]
  · intro z _ hz
    rw [swapMatrix_apply,
      if_neg (show ¬(x.1 = z.2 ∧ x.2 = z.1) from fun h => hz (Prod.ext h.2.symm h.1.symm)),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(M Swap)_{x, y} = M_{x, (y₂, y₁)}`. -/
theorem mul_swapMatrix_apply {α : Type*} (M : Matrix α (ι × ι) ℂ) (x : α) (y : ι × ι) :
    (M * swapMatrix ι) x y = M x (y.2, y.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y.2, y.1)]
  · rw [swapMatrix_apply,
      if_pos (show (y.2, y.1).1 = y.2 ∧ (y.2, y.1).2 = y.1 from ⟨rfl, rfl⟩), mul_one]
  · intro z _ hz
    rw [swapMatrix_apply,
      if_neg (show ¬(z.1 = y.2 ∧ z.2 = y.1) from fun h => hz (Prod.ext h.1 h.2)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LCBellAAux

theorem swapMatrix_mul_self : swapMatrix ι * swapMatrix ι = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [LCBellAAux.swapMatrix_mul_apply, swapMatrix_apply, Matrix.one_apply]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

theorem swapMatrix_isHermitian : (swapMatrix ι).IsHermitian := by
  show (swapMatrix ι)ᴴ = swapMatrix ι
  ext x y
  rw [Matrix.conjTranspose_apply, swapMatrix_apply, swapMatrix_apply]
  by_cases h : y.1 = x.2 ∧ y.2 = x.1
  · rw [if_pos h, if_pos (show x.1 = y.2 ∧ x.2 = y.1 from ⟨h.2.symm, h.1.symm⟩), star_one]
  · rw [if_neg h,
      if_neg (show ¬(x.1 = y.2 ∧ x.2 = y.1) from fun hh => h ⟨hh.2.symm, hh.1.symm⟩),
      star_zero]

/-- Conjugation by the swap exchanges the tensor factors: `Swap (A ⊗ B) Swap = B ⊗ A`. -/
theorem swapMatrix_mul_kronecker_mul_swapMatrix (A B : Matrix ι ι ℂ) :
    swapMatrix ι * (A ⊗ₖ B) * swapMatrix ι = B ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [LCBellAAux.mul_swapMatrix_apply, LCBellAAux.swapMatrix_mul_apply]
  simp only [Matrix.kroneckerMap_apply]
  ring

end BellProjector

/-! ### The private wire on the data register (D3, C1) -/

section DataWire

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The outward branch of the private wire (`eq:private`): `|x⟩ ↦ |x⟩_u |Φ⟩_{vO}`, as an
operator `ι → ι × (ι × ι)` (output `O`, then the environment `(u, v)`).  Its Kraus operator with
label `(u, v)` is `n^{-1/2} |v⟩⟨u|`. -/
def wireOut : Matrix (ι × (ι × ι)) ι ℂ :=
  Matrix.of fun p x =>
    if p.2.1 = x ∧ p.2.2 = p.1 then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0

/-- The return branch of the private wire (`eq:private`): `|x⟩ ↦ |x⟩_v |Φ⟩_{uO}`.  Its Kraus
operator with label `(u, v)` is `n^{-1/2} |u⟩⟨v|`. -/
def wireRet : Matrix (ι × (ι × ι)) ι ℂ :=
  Matrix.of fun p x =>
    if p.2.2 = x ∧ p.2.1 = p.1 then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0

variable {ι}

theorem wireOut_apply (y u v x : ι) :
    wireOut ι (y, (u, v)) x =
      if u = x ∧ v = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0 :=
  rfl

theorem wireRet_apply (y u v x : ι) :
    wireRet ι (y, (u, v)) x =
      if v = x ∧ u = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0 :=
  rfl

namespace LCBellAAux

/-- `(V_outᴴ M)_{x, z} = (card ι)^{-1/2} ∑_y M_{(y, (x, y)), z}`. -/
theorem conjTranspose_wireOut_mul_apply {α : Type*} (M : Matrix (ι × (ι × ι)) α ℂ) (x : ι)
    (z : α) :
    ((wireOut ι)ᴴ * M) x z = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ y, M (y, (x, y)) z := by
  rw [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · rw [Matrix.conjTranspose_apply, wireOut_apply,
      if_pos (show x = x ∧ y = y from ⟨rfl, rfl⟩), star_inv_sqrt]
  · intro v _ hv
    rw [Matrix.conjTranspose_apply, wireOut_apply,
      if_neg (show ¬(x = x ∧ v = y) from fun h => hv h.2), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.conjTranspose_apply, wireOut_apply,
      if_neg (show ¬(u = x ∧ v = y) from fun h => hu h.1), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(V_retᴴ M)_{x, z} = (card ι)^{-1/2} ∑_y M_{(y, (y, x)), z}`. -/
theorem conjTranspose_wireRet_mul_apply {α : Type*} (M : Matrix (ι × (ι × ι)) α ℂ) (x : ι)
    (z : α) :
    ((wireRet ι)ᴴ * M) x z = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ y, M (y, (y, x)) z := by
  rw [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [Matrix.conjTranspose_apply, wireRet_apply,
      if_pos (show x = x ∧ y = y from ⟨rfl, rfl⟩), star_inv_sqrt]
  · intro v _ hv
    rw [Matrix.conjTranspose_apply, wireRet_apply,
      if_neg (show ¬(v = x ∧ y = y) from fun h => hv h.1), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.conjTranspose_apply, wireRet_apply,
      if_neg (show ¬(v = x ∧ u = y) from fun h => hu h.2), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(M V_out)_{w, x} = (card ι)^{-1/2} ∑_y M_{w, (y, (x, y))}`. -/
theorem mul_wireOut_apply {α : Type*} (M : Matrix α (ι × (ι × ι)) ℂ) (w : α) (x : ι) :
    (M * wireOut ι) w x = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ y, M w (y, (x, y)) := by
  rw [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · rw [wireOut_apply, if_pos (show x = x ∧ y = y from ⟨rfl, rfl⟩), mul_comm]
  · intro v _ hv
    rw [wireOut_apply, if_neg (show ¬(x = x ∧ v = y) from fun h => hv h.2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [wireOut_apply, if_neg (show ¬(u = x ∧ v = y) from fun h => hu h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(M V_ret)_{w, x} = (card ι)^{-1/2} ∑_y M_{w, (y, (y, x))}`. -/
theorem mul_wireRet_apply {α : Type*} (M : Matrix α (ι × (ι × ι)) ℂ) (w : α) (x : ι) :
    (M * wireRet ι) w x = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ y, M w (y, (y, x)) := by
  rw [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [wireRet_apply, if_pos (show x = x ∧ y = y from ⟨rfl, rfl⟩), mul_comm]
  · intro v _ hv
    rw [wireRet_apply, if_neg (show ¬(v = x ∧ y = y) from fun h => hv h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [wireRet_apply, if_neg (show ¬(v = x ∧ u = y) from fun h => hu h.2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(V_out N)_{(y, (u, v)), z} = [v = y] (card ι)^{-1/2} N_{u, z}`. -/
theorem wireOut_mul_apply {α : Type*} (N : Matrix ι α ℂ) (y u v : ι) (z : α) :
    (wireOut ι * N) (y, (u, v)) z =
      if v = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * N u z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hv : v = y
  · rw [if_pos hv, Finset.sum_eq_single u]
    · rw [wireOut_apply, if_pos (show u = u ∧ v = y from ⟨rfl, hv⟩)]
    · intro x _ hx
      rw [wireOut_apply, if_neg (show ¬(u = x ∧ v = y) from fun h => hx h.1.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun x _ => by
      rw [wireOut_apply, if_neg (show ¬(u = x ∧ v = y) from fun h => hv h.2), zero_mul]

/-- `(V_ret N)_{(y, (u, v)), z} = [u = y] (card ι)^{-1/2} N_{v, z}`. -/
theorem wireRet_mul_apply {α : Type*} (N : Matrix ι α ℂ) (y u v : ι) (z : α) :
    (wireRet ι * N) (y, (u, v)) z =
      if u = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * N v z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hu : u = y
  · rw [if_pos hu, Finset.sum_eq_single v]
    · rw [wireRet_apply, if_pos (show v = v ∧ u = y from ⟨rfl, hu⟩)]
    · intro x _ hx
      rw [wireRet_apply, if_neg (show ¬(v = x ∧ u = y) from fun h => hx h.1.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hu]
    exact Finset.sum_eq_zero fun x _ => by
      rw [wireRet_apply, if_neg (show ¬(v = x ∧ u = y) from fun h => hu h.2), zero_mul]

/-- `(M V_outᴴ)_{w, (y, (u, v))} = [v = y] (card ι)^{-1/2} M_{w, u}`. -/
theorem mul_conjTranspose_wireOut_apply {α : Type*} (M : Matrix α ι ℂ) (w : α) (y u v : ι) :
    (M * (wireOut ι)ᴴ) w (y, (u, v)) =
      if v = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * M w u else 0 := by
  rw [Matrix.mul_apply]
  by_cases hv : v = y
  · rw [if_pos hv, Finset.sum_eq_single u]
    · rw [Matrix.conjTranspose_apply, wireOut_apply,
        if_pos (show u = u ∧ v = y from ⟨rfl, hv⟩), star_inv_sqrt, mul_comm]
    · intro x _ hx
      rw [Matrix.conjTranspose_apply, wireOut_apply,
        if_neg (show ¬(u = x ∧ v = y) from fun h => hx h.1.symm), star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun x _ => by
      rw [Matrix.conjTranspose_apply, wireOut_apply,
        if_neg (show ¬(u = x ∧ v = y) from fun h => hv h.2), star_zero, mul_zero]

/-- `(M V_retᴴ)_{w, (y, (u, v))} = [u = y] (card ι)^{-1/2} M_{w, v}`. -/
theorem mul_conjTranspose_wireRet_apply {α : Type*} (M : Matrix α ι ℂ) (w : α) (y u v : ι) :
    (M * (wireRet ι)ᴴ) w (y, (u, v)) =
      if u = y then (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * M w v else 0 := by
  rw [Matrix.mul_apply]
  by_cases hu : u = y
  · rw [if_pos hu, Finset.sum_eq_single v]
    · rw [Matrix.conjTranspose_apply, wireRet_apply,
        if_pos (show v = v ∧ u = y from ⟨rfl, hu⟩), star_inv_sqrt, mul_comm]
    · intro x _ hx
      rw [Matrix.conjTranspose_apply, wireRet_apply,
        if_neg (show ¬(v = x ∧ u = y) from fun h => hx h.1.symm), star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hu]
    exact Finset.sum_eq_zero fun x _ => by
      rw [Matrix.conjTranspose_apply, wireRet_apply,
        if_neg (show ¬(v = x ∧ u = y) from fun h => hu h.2), star_zero, mul_zero]

end LCBellAAux

/-- The outward branch is an isometry. -/
theorem wireOut_isometry : (wireOut ι)ᴴ * wireOut ι = 1 := by
  ext x x'
  have hc := LCBellAAux.card_ne_zero_of x
  rw [LCBellAAux.conjTranspose_wireOut_mul_apply, Matrix.one_apply]
  simp only [wireOut_apply, eq_self_iff_true, and_true]
  by_cases h : x = x'
  · subst h
    simp only [eq_self_iff_true, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, LCBellAAux.inv_sqrt_card_mul_self, mul_inv_cancel₀ hc]
  · simp only [h, if_false, Finset.sum_const_zero, mul_zero]

/-- The return branch is an isometry. -/
theorem wireRet_isometry : (wireRet ι)ᴴ * wireRet ι = 1 := by
  ext x x'
  have hc := LCBellAAux.card_ne_zero_of x
  rw [LCBellAAux.conjTranspose_wireRet_mul_apply, Matrix.one_apply]
  simp only [wireRet_apply, eq_self_iff_true, and_true]
  by_cases h : x = x'
  · subst h
    simp only [eq_self_iff_true, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, LCBellAAux.inv_sqrt_card_mul_self, mul_inv_cancel₀ hc]
  · simp only [h, if_false, Finset.sum_const_zero, mul_zero]

/-- C1, Bell-transfer form of the outward branch: an operator `L` on the output moves to `Lᵀ` on
the fresh environment register `v`, `(L_O ⊗ 1) V_out = (1_O ⊗ 1_u ⊗ Lᵀ_v) V_out`. -/
theorem wireOut_transfer (L : Matrix ι ι ℂ) :
    (L ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℂ)) * wireOut ι =
      ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix ι ι ℂ) ⊗ₖ Lᵀ)) * wireOut ι := by
  ext ⟨y, u, v⟩ x
  rw [LCBellAAux.mul_wireOut_apply, LCBellAAux.mul_wireOut_apply]
  congr 1
  by_cases hu : u = x
  · subst hu
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
      Prod.mk.injEq, eq_self_iff_true, true_and, if_true, mul_ite, ite_mul, mul_one, mul_zero,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hu, false_and,
      if_false, mul_zero, zero_mul, Finset.sum_const_zero]

/-- C1, Bell-transfer form of the return branch: `(L_O ⊗ 1) V_ret = (1_O ⊗ Lᵀ_u ⊗ 1_v) V_ret`. -/
theorem wireRet_transfer (L : Matrix ι ι ℂ) :
    (L ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℂ)) * wireRet ι =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (Lᵀ ⊗ₖ (1 : Matrix ι ι ℂ))) * wireRet ι := by
  ext ⟨y, u, v⟩ x
  rw [LCBellAAux.mul_wireRet_apply, LCBellAAux.mul_wireRet_apply]
  congr 1
  by_cases hv : v = x
  · subst hv
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
      Prod.mk.injEq, eq_self_iff_true, and_true, if_true, mul_ite, ite_mul, mul_one, mul_zero,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hv, and_false,
      if_false, mul_zero, zero_mul, Finset.sum_const_zero]

/-- C1, compression of the outward branch: an operator `X` on the environment `(u, v)` compresses
to `n⁻¹ Tr_v X`, an operator on `u ≅` the input: `V_outᴴ (1_O ⊗ X) V_out = n⁻¹ Tr_v X`. -/
theorem wireOut_compression (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (wireOut ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * wireOut ι =
      (Fintype.card ι : ℂ)⁻¹ • QIT.partialTraceB X := by
  ext x x'
  rw [LCBellAAux.mul_wireOut_apply]
  simp only [LCBellAAux.conjTranspose_wireOut_mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul, QIT.partialTraceB]
  rw [← Finset.mul_sum, ← mul_assoc, LCBellAAux.inv_sqrt_card_mul_self]

/-- C1, compression of the return branch (`u ↔ v`): `V_retᴴ (1_O ⊗ X) V_ret = n⁻¹ Tr_u X`. -/
theorem wireRet_compression (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (wireRet ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * wireRet ι =
      (Fintype.card ι : ℂ)⁻¹ • QIT.partialTraceA X := by
  ext x x'
  rw [LCBellAAux.mul_wireRet_apply]
  simp only [LCBellAAux.conjTranspose_wireRet_mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul, QIT.partialTraceA]
  rw [← Finset.mul_sum, ← mul_assoc, LCBellAAux.inv_sqrt_card_mul_self]

/-- (L3), traceless fresh half, outward: with `R` on the stored input `u` and `Q` on the fresh
register `v`, `V_outᴴ (1_O ⊗ R_u ⊗ Q_v) V_out = av(Q) R`; it vanishes for traceless `Q`. -/
theorem wireOut_fresh (R Q : Matrix ι ι ℂ) :
    (wireOut ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ (R ⊗ₖ Q)) * wireOut ι =
      (Q.trace / Fintype.card ι) • R := by
  rw [wireOut_compression]
  ext i i'
  simp only [Matrix.smul_apply, smul_eq_mul, QIT.partialTraceB, Matrix.kroneckerMap_apply,
    Matrix.trace, Matrix.diag_apply, div_eq_mul_inv]
  rw [← Finset.mul_sum]
  ring

/-- (L3), traceless fresh half, return: with `Q` on the fresh register `u` and `R` on the stored
input `v`, `V_retᴴ (1_O ⊗ Q_u ⊗ R_v) V_ret = av(Q) R`. -/
theorem wireRet_fresh (Q R : Matrix ι ι ℂ) :
    (wireRet ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ (Q ⊗ₖ R)) * wireRet ι =
      (Q.trace / Fintype.card ι) • R := by
  rw [wireRet_compression]
  ext i i'
  simp only [Matrix.smul_apply, smul_eq_mul, QIT.partialTraceA, Matrix.kroneckerMap_apply,
    Matrix.trace, Matrix.diag_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- C1 / `eq:pad` on the data register: the two branches share their labels, and the block
between the paths is transposed and scaled, `Tr_{uv} (V_out ρ V_retᴴ) = ρᵀ / n`. -/
theorem wire_cross_data (ρ : Matrix ι ι ℂ) :
    QIT.partialTraceB (wireOut ι * ρ * (wireRet ι)ᴴ) = (Fintype.card ι : ℂ)⁻¹ • ρᵀ := by
  ext y y'
  simp only [QIT.partialTraceB, Fintype.sum_prod_type,
    LCBellAAux.mul_conjTranspose_wireRet_apply, LCBellAAux.wireOut_mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← LCBellAAux.inv_sqrt_card_mul_self ι]
  ring

/-- The other block between the paths: `Tr_{uv} (V_ret ρ V_outᴴ) = ρᵀ / n`. -/
theorem wire_cross_data' (ρ : Matrix ι ι ℂ) :
    QIT.partialTraceB (wireRet ι * ρ * (wireOut ι)ᴴ) = (Fintype.card ι : ℂ)⁻¹ • ρᵀ := by
  ext y y'
  simp only [QIT.partialTraceB, Fintype.sum_prod_type,
    LCBellAAux.mul_conjTranspose_wireOut_apply, LCBellAAux.wireRet_mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← LCBellAAux.inv_sqrt_card_mul_self ι]
  ring

/-- Within the outward path the data are completely depolarised:
`Tr_{uv} (V_out ρ V_outᴴ) = av(ρ) I`. -/
theorem wireOut_diag (ρ : Matrix ι ι ℂ) :
    QIT.partialTraceB (wireOut ι * ρ * (wireOut ι)ᴴ) =
      (ρ.trace / Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  ext y y'
  simp only [QIT.partialTraceB, Fintype.sum_prod_type,
    LCBellAAux.mul_conjTranspose_wireOut_apply, LCBellAAux.wireOut_mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : y = y'
  · subst h
    simp only [eq_self_iff_true, if_true]
    rw [Matrix.trace, div_eq_mul_inv, ← LCBellAAux.inv_sqrt_card_mul_self ι, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply]
    ring
  · have h' : ¬y' = y := fun e => h e.symm
    simp only [h, h', if_false]

/-- Within the return path the data are completely depolarised:
`Tr_{uv} (V_ret ρ V_retᴴ) = av(ρ) I`. -/
theorem wireRet_diag (ρ : Matrix ι ι ℂ) :
    QIT.partialTraceB (wireRet ι * ρ * (wireRet ι)ᴴ) =
      (ρ.trace / Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  ext y y'
  simp only [QIT.partialTraceB, Fintype.sum_prod_type,
    LCBellAAux.mul_conjTranspose_wireRet_apply, LCBellAAux.wireRet_mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : y = y'
  · subst h
    simp only [eq_self_iff_true, if_true]
    rw [Matrix.trace, div_eq_mul_inv, ← LCBellAAux.inv_sqrt_card_mul_self ι, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply]
    ring
  · have h' : ¬y' = y := fun e => h e.symm
    simp only [h, h', if_false]

end DataWire

end
end Indefinite.LC
