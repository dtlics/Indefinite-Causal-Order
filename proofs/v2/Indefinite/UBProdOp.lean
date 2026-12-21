import Indefinite.TCOpNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Product operators on `k` registers (`UBProdOp`)

Paper: Appendix G (`decoder.tex`).
* §G.1 "Selecting one port coherently": the program `(σ_k^{1/2} ⊗ I)|Ω⟩^{⊗k}` is sent through
  `k` calls to `C`, and the states are "permutation-invariant states with marginal `σ_{k−1}` on
  any `k−1` registers and `σ_0 = 1`"; the retrieval map routes "the `s`th returned port" and
  prepares `σ_{k−1,ŝ}` on the other ports.
* §G.2 "Preparing the middle ports": `σ_k = E τ^{⊗k}`; the target block
  `∑_s (E_ij)_s ⊗ σ_{N−1,ŝ} − N δ_ij σ_N` "is exactly the average derivative of
  `F(τ) = τ^{⊗N}`"; `G_B` and `σ_N` have the `Ū ⊗ U^{⊗N}` and `U^{⊗N}` symmetries.

The paper uses the algebra of these product operators without comment.

Plan: Tier C outline Part 5.5, row `UBProdOp` ("products on `Fin k → Fin d`; Kronecker
reindexing; sums with `Fin.insertNthEquiv`"); upper-bound outline Part 5.2, module 3, and the
generic tool G8 of Part 2.0. The frozen mirrors `piKraus`, `piKraus_complete`,
`batchKraus_complete` and `batch` listed under module 3 live in `TCBase` (master plan R2), which
this file does not import: `TC.piKraus A i = prodOp (fun s => A (i s))` holds by `rfl`, and
`prodOp_complete` is `piKraus_complete` in this form.

Consumers: `UBSchur` (unitary and diagonal tensor powers and type counts, for Schur's lemma and
type-diagonality), `UBPortProgram` (completeness, slot splits of `∏_s C (e s) (o s) (x s)`, sums
over tuples split at a slot), `UBWishart` (Hermitian, trace, positive definite, permutation
invariance, slot marginals and `U^{⊗k}` covariance of `τ^{⊗k}`), and through them
`UBPortDecoder`, `UBBellProgram`, `UBMiddleProgram`, `UBTensorCommute` (the line derivative of
`(τ + εH)^{⊗N}`, UB §2.6 B7 and B9a).

## Conventions

* The `k`-fold product register has the basis `Fin k → α` (in the paper `α = Fin d`); slot
  `s : Fin k` is the `s`-th register. `prodOp X = X 0 ⊗ ⋯ ⊗ X (k-1)` is rectangular when the
  `X s` are. For `k = 0` it is the `1 × 1` matrix `1` (`prodOp_fin_zero`; the paper's `σ_0 = 1`).
* `tpow k X = prodOp (fun _ => X)` is reducible, so every `prodOp` lemma applies to it.
* `slotEquiv α s : α × (Fin k → α) ≃ (Fin (k+1) → α)` is `Fin.insertNthEquiv`: it puts the first
  component in slot `s` (`(a, x) ↦ Fin.insertNth s a x`, inverse `z ↦ (z s, s.removeNth z)`).
* `slotKron s K M` acts as `K` on slot `s` and as `M` on the remaining `k` slots in their order
  (the paper's `K_s ⊗ M_ŝ`); `partialTraceSlot s` traces out slot `s`.
* `regSlotEquiv γ α s : (γ × α) × (Fin k → α) ≃ γ × (Fin (k+1) → α)` does the same next to a first
  register `γ` (the target), for operators on the target and one port such as `|Ω⟩⟨Ω|_{𝒯ℐ_s}`.
* `typeCount a x = #{s | x s = a}` is the type of the word `x`.
* Norms are the L2 operator norms of `TCOpNorm` (`open scoped Matrix.Norms.L2Operator`).

## Contents

* algebra: `prodOp_mul`, `prodOp_conjTranspose`, `prodOp_one`, `prodOp_diagonal`, `prodOp_smul`,
  `prodOp_sum`, `prodOp_conj`, `prodOp_isometry`, `prodOp_mem_unitary`, `trace_prodOp`,
  `prodOp_apply_comp_perm`; completeness `sum_prodOp_conjTranspose_mul`, `prodOp_complete`;
* positivity: `prodOp_isHermitian`, `prodOp_posSemidef`, `prodOp_posDef`;
* slots: `slotEquiv`, `sum_insertNth`, `sum_filter_slot_eq`, `slotKron` (`slotKron_mul`,
  `slotKron_conjTranspose`, `slotKron_one`, linearity), `prodOp_split` (and the plan's literal
  form `prodOp_split_reindex`), `prodOp_apply_insertNth`, `prodOp_update`, `regSlotEquiv`,
  `kronecker_slotKron`;
* marginals: `partialTraceSlot`, `partialTraceSlot_slotKron`, `partialTraceSlot_prodOp`,
  `sum_prodOp_apply_insertNth`, `trace_partialTraceSlot`, `trace_slotKron`;
* the line derivative (G8): `prodOp_update_apply`, `hasDerivAt_prodOp_apply`,
  `hasDerivAt_tpow_entry`;
* types of words: `typeCount`, `typeCount_le`, `sum_typeCount`, `typeCount_comp_perm`,
  `prod_comp_eq_prod_pow_typeCount`;
* norms: `norm_slotKron_le`, `norm_prodOp_le`;
* tensor powers: `tpow` and `tpow_apply`, `tpow_mul`, `tpow_conjTranspose`, `tpow_one`,
  `tpow_diagonal`, `tpow_conj`, `tpow_mem_unitary`, `trace_tpow`, `tpow_isHermitian`,
  `tpow_posSemidef`, `tpow_posDef`, `tpow_split`, `tpow_apply_insertNth`, `tpow_apply_comp_perm`,
  `partialTraceSlot_tpow`, `prodOp_update_const`, `hasDerivAt_tpow_apply` (the derivative of
  `(τ + εH)^{⊗(k+1)}` is `∑_s slotKron s H (tpow k τ)`, entrywise).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

variable {k : ℕ} {α β γ γ' : Type*}

/-! ### Product operators -/

/-- **G8.** The product operator `X 0 ⊗ X 1 ⊗ ⋯ ⊗ X (k-1)` on `k` registers, in the basis
`Fin k → α`: `prodOp X x y = ∏ s, X s (x s) (y s)`. For `X = A ∘ i` it is the frozen
`piKraus A i`; for constant `X` it is the tensor power `tpow k X`. -/
def prodOp (X : Fin k → Matrix α β ℂ) : Matrix (Fin k → α) (Fin k → β) ℂ :=
  Matrix.of fun x y => ∏ s, X s (x s) (y s)

@[simp] theorem prodOp_apply (X : Fin k → Matrix α β ℂ) (x : Fin k → α) (y : Fin k → β) :
    prodOp X x y = ∏ s, X s (x s) (y s) :=
  rfl

/-- The tensor power `X^{⊗k}` (reducible: every `prodOp` lemma applies). -/
abbrev tpow (k : ℕ) (X : Matrix α β ℂ) : Matrix (Fin k → α) (Fin k → β) ℂ :=
  prodOp fun _ : Fin k => X

/-- No registers: the `1 × 1` identity (the paper's `σ_0 = 1`). -/
theorem prodOp_fin_zero [DecidableEq α] (X : Fin 0 → Matrix α α ℂ) : prodOp X = 1 := by
  ext x y
  obtain rfl := Subsingleton.elim x y
  simp

/-- **G8.** `(⊗ X_s)(⊗ Y_s) = ⊗ (X_s Y_s)`. -/
theorem prodOp_mul [Fintype β] (X : Fin k → Matrix α β ℂ) (Y : Fin k → Matrix β γ ℂ) :
    prodOp X * prodOp Y = prodOp fun s => X s * Y s := by
  ext x z
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- **G8.** `(⊗ X_s)ᴴ = ⊗ X_sᴴ`. -/
theorem prodOp_conjTranspose (X : Fin k → Matrix α β ℂ) :
    (prodOp X)ᴴ = prodOp fun s => (X s)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp_apply, star_prod]

/-- **G8.** Products of diagonal matrices are diagonal. -/
theorem prodOp_diagonal [DecidableEq α] (D : Fin k → α → ℂ) :
    prodOp (fun s => diagonal (D s)) = diagonal fun x => ∏ s, D s (x s) := by
  ext x y
  simp only [prodOp_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- **G8.** `⊗ 1 = 1`. -/
theorem prodOp_one [DecidableEq α] : prodOp (fun _ : Fin k => (1 : Matrix α α ℂ)) = 1 := by
  have h := prodOp_diagonal (k := k) (fun (_ : Fin k) (_ : α) => (1 : ℂ))
  simp only [Matrix.diagonal_one, Finset.prod_const_one] at h
  exact h

/-- Scalars factor out of every slot. -/
theorem prodOp_smul (c : Fin k → ℂ) (X : Fin k → Matrix α β ℂ) :
    prodOp (fun s => c s • X s) = (∏ s, c s) • prodOp X := by
  ext x y
  simp only [prodOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- **Multilinearity.** A product of sums is the sum, over all choices of one term per slot, of
the products. -/
theorem prodOp_sum {ι : Type*} [Fintype ι] (F : Fin k → ι → Matrix α β ℂ) :
    prodOp (fun s => ∑ i, F s i) = ∑ e : Fin k → ι, prodOp fun s => F s (e s) := by
  ext x y
  simp only [prodOp_apply, Matrix.sum_apply]
  exact Fintype.prod_sum fun (s : Fin k) (i : ι) => F s i (x s) (y s)

/-- **G8.** `Tr (⊗ X_s) = ∏ Tr X_s`. -/
theorem trace_prodOp [Fintype α] (X : Fin k → Matrix α α ℂ) :
    (prodOp X).trace = ∏ s, (X s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, prodOp_apply]
  exact (Fintype.prod_sum fun (s : Fin k) (a : α) => X s a a).symm

/-- Conjugation slot by slot: `⊗ (U_s X_s U_sᴴ) = (⊗ U_s)(⊗ X_s)(⊗ U_s)ᴴ`. -/
theorem prodOp_conj [Fintype α] (U : Fin k → Matrix β α ℂ) (X : Fin k → Matrix α α ℂ) :
    prodOp (fun s => U s * X s * (U s)ᴴ) = prodOp U * prodOp X * (prodOp U)ᴴ := by
  rw [prodOp_conjTranspose, prodOp_mul, prodOp_mul]

/-- Products of isometries are isometries (for instance `V_C^{⊗k}`). -/
theorem prodOp_isometry [Fintype α] [DecidableEq β] {X : Fin k → Matrix α β ℂ}
    (h : ∀ s, (X s)ᴴ * X s = 1) : (prodOp X)ᴴ * prodOp X = 1 := by
  rw [prodOp_conjTranspose, prodOp_mul]
  simp only [h, prodOp_one]

/-- Products of unitaries are unitary (for instance `U^{⊗k}` and `Ū^{⊗k}`). -/
theorem prodOp_mem_unitary [Fintype α] [DecidableEq α] {X : Fin k → Matrix α α ℂ}
    (h : ∀ s, X s ∈ unitary (Matrix α α ℂ)) :
    prodOp X ∈ unitary (Matrix (Fin k → α) (Fin k → α) ℂ) := by
  have h1 : ∀ s, (X s)ᴴ * X s = 1 := fun s => Unitary.star_mul_self_of_mem (h s)
  have h2 : ∀ s, X s * (X s)ᴴ = 1 := fun s => Unitary.mul_star_self_of_mem (h s)
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, prodOp_conjTranspose, prodOp_mul,
    prodOp_mul]
  simp only [h1, h2]
  exact ⟨prodOp_one, prodOp_one⟩

/-- **Permutations of the slots.** Relabelling the slots of both words by `π` permutes the
factors: `prodOp X (x ∘ π) (y ∘ π) = prodOp (X ∘ π.symm) x y`; for a tensor power the entries
are invariant (W4.3, `sigmaW_perm`). -/
theorem prodOp_apply_comp_perm (X : Fin k → Matrix α β ℂ) (π : Equiv.Perm (Fin k))
    (x : Fin k → α) (y : Fin k → β) :
    prodOp X (x ∘ π) (y ∘ π) = prodOp (fun s => X (π.symm s)) x y := by
  simp only [prodOp_apply, Function.comp_apply]
  exact Fintype.prod_equiv π _ _ fun s => by simp

/-! ### Completeness of the product Kraus family -/

/-- `∑_e (⊗ A_{e s})ᴴ (⊗ A_{e s}) = ⊗ (∑_i A_iᴴ A_i)` (G8, from multilinearity). -/
theorem sum_prodOp_conjTranspose_mul {I : Type*} [Fintype I] [Fintype α]
    (A : I → Matrix α β ℂ) :
    ∑ e : Fin k → I, (prodOp fun s => A (e s))ᴴ * prodOp (fun s => A (e s)) =
      prodOp fun _ => ∑ i, (A i)ᴴ * A i := by
  rw [prodOp_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [prodOp_conjTranspose, prodOp_mul]

/-- **KC (`piKraus_complete` in `prodOp` form).** The product of a complete Kraus family is
complete, for every `k` (including `k = 0`). This is the contraction "`∑_e C_eᴴ C_e = 1` in each
slot" of UB A0, A1' and A3. -/
theorem prodOp_complete {I : Type*} [Fintype I] [Fintype α] [DecidableEq β]
    (A : I → Matrix α β ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ e : Fin k → I, (prodOp fun s => A (e s))ᴴ * prodOp (fun s => A (e s)) = 1 := by
  rw [sum_prodOp_conjTranspose_mul, hA, prodOp_one]

/-! ### Positivity -/

theorem prodOp_isHermitian {X : Fin k → Matrix α α ℂ} (h : ∀ s, (X s).IsHermitian) :
    (prodOp X).IsHermitian := by
  show (prodOp X)ᴴ = prodOp X
  rw [prodOp_conjTranspose]
  exact congrArg prodOp (funext fun s => (h s).eq)

/-- Slot `s` split off as a reindexed Kronecker product along `Fin.insertNthEquiv` (the content of
`prodOp_split` below, stated here because `slotKron` is introduced later in the file). -/
private theorem prodOp_eq_submatrix_kronecker_aux {n : ℕ} (X : Fin (n + 1) → Matrix α β ℂ)
    (s : Fin (n + 1)) :
    prodOp X = (X s ⊗ₖ prodOp fun r => X (s.succAbove r)).submatrix
      (Fin.insertNthEquiv (fun _ => α) s).symm (Fin.insertNthEquiv (fun _ => β) s).symm := by
  ext z w
  exact Fin.prod_univ_succAbove (fun r => X r (z r) (w r)) s

/-- `prodOp_posSemidef` by induction on the number of slots: split off slot `0`, so the product
is a reindexed Kronecker product (`PosSemidef.kronecker`, `PosSemidef.submatrix`). -/
private theorem prodOp_posSemidef_aux [Fintype α] [DecidableEq α] (n : ℕ) :
    ∀ X : Fin n → Matrix α α ℂ, (∀ s, (X s).PosSemidef) → (prodOp X).PosSemidef := by
  induction n with
  | zero =>
    intro X _
    rw [prodOp_fin_zero]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    intro X h
    rw [prodOp_eq_submatrix_kronecker_aux X 0]
    exact ((h 0).kronecker (ih (fun r => X (Fin.succAbove 0 r)) fun r => h _)).submatrix _

/-- `prodOp_posDef` by induction on the number of slots (as `prodOp_posSemidef_aux`). -/
private theorem prodOp_posDef_aux [Fintype α] [DecidableEq α] (n : ℕ) :
    ∀ X : Fin n → Matrix α α ℂ, (∀ s, (X s).PosDef) → (prodOp X).PosDef := by
  induction n with
  | zero =>
    intro X _
    rw [prodOp_fin_zero]
    exact Matrix.PosDef.one
  | succ n ih =>
    intro X h
    rw [prodOp_eq_submatrix_kronecker_aux X 0]
    exact ((h 0).kronecker (ih (fun r => X (Fin.succAbove 0 r)) fun r => h _)).submatrix
      (Fin.insertNthEquiv (fun _ => α) 0).symm.injective

/-- **G8.** Products of positive semidefinite matrices are positive semidefinite. -/
theorem prodOp_posSemidef [Fintype α] {X : Fin k → Matrix α α ℂ}
    (h : ∀ s, (X s).PosSemidef) : (prodOp X).PosSemidef := by
  classical
  exact prodOp_posSemidef_aux k X h

/-- **G8.** Products of positive definite matrices are positive definite (W4.2: `τ^{⊗k} ≻ 0`
for `τ ≻ 0`). -/
theorem prodOp_posDef [Fintype α] {X : Fin k → Matrix α α ℂ}
    (h : ∀ s, (X s).PosDef) : (prodOp X).PosDef := by
  classical
  exact prodOp_posDef_aux k X h

/-! ### Slots: `Fin.insertNthEquiv` -/

/-- Slot `s` split off a tuple: `slotEquiv α s (a, x) = Fin.insertNth s a x`, with inverse
`z ↦ (z s, s.removeNth z)` (`Fin.insertNthEquiv`). -/
def slotEquiv (α : Type*) (s : Fin (k + 1)) : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
  Fin.insertNthEquiv (fun _ => α) s

@[simp] theorem slotEquiv_apply (s : Fin (k + 1)) (p : α × (Fin k → α)) :
    slotEquiv α s p = Fin.insertNth s p.1 p.2 :=
  rfl

@[simp] theorem slotEquiv_symm_apply (s : Fin (k + 1)) (z : Fin (k + 1) → α) :
    (slotEquiv α s).symm z = (z s, s.removeNth z) :=
  rfl

/-- **Sums with `Fin.insertNthEquiv`.** A sum over `(k+1)`-tuples, split at slot `s`. -/
theorem sum_insertNth {M : Type*} [AddCommMonoid M] [Fintype α] (s : Fin (k + 1))
    (f : (Fin (k + 1) → α) → M) :
    ∑ z, f z = ∑ a, ∑ x : Fin k → α, f (Fin.insertNth s a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (slotEquiv α s) _ _ fun _ => rfl).symm

/-- A sum over the tuples with a fixed letter in slot `s` (the sum `∑_{x̃ : x̃ s = t}` in the
retrieval map, UB §2.1). -/
theorem sum_filter_slot_eq {M : Type*} [AddCommMonoid M] [Fintype α] [DecidableEq α]
    (s : Fin (k + 1)) (a : α) (f : (Fin (k + 1) → α) → M) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (k + 1) → α => z s = a), f z =
      ∑ x : Fin k → α, f (Fin.insertNth s a x) := by
  rw [Finset.sum_filter, sum_insertNth s, Fintype.sum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- **Kronecker reindexing.** `slotKron s K M` acts as `K` on slot `s` and as `M` on the other
`k` slots, in their order: `K ⊗ M` reindexed by `slotEquiv`. The paper's `(E_ij)_s ⊗ σ_{N−1,ŝ}`
is `slotKron s (E i j) σ_{N-1}`. -/
def slotKron (s : Fin (k + 1)) (K : Matrix α β ℂ) (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    Matrix (Fin (k + 1) → α) (Fin (k + 1) → β) ℂ :=
  Matrix.reindex (slotEquiv α s) (slotEquiv β s) (K ⊗ₖ M)

@[simp] theorem slotKron_apply (s : Fin (k + 1)) (K : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) (z : Fin (k + 1) → α) (w : Fin (k + 1) → β) :
    slotKron s K M z w = K (z s) (w s) * M (s.removeNth z) (s.removeNth w) :=
  rfl

theorem slotKron_apply_insertNth (s : Fin (k + 1)) (K : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) (a : α) (b : β) (x : Fin k → α) (y : Fin k → β) :
    slotKron s K M (Fin.insertNth s a x) (Fin.insertNth s b y) = K a b * M x y := by
  simp only [slotKron_apply, Fin.insertNth_apply_same, Fin.removeNth_insertNth]

theorem slotKron_mul [Fintype β] (s : Fin (k + 1)) (K : Matrix α β ℂ) (K' : Matrix β γ ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) (M' : Matrix (Fin k → β) (Fin k → γ) ℂ) :
    slotKron s K M * slotKron s K' M' = slotKron s (K * K') (M * M') := by
  simp only [slotKron, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

theorem slotKron_conjTranspose (s : Fin (k + 1)) (K : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    (slotKron s K M)ᴴ = slotKron s Kᴴ Mᴴ := by
  simp only [slotKron, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]

theorem slotKron_one [DecidableEq α] (s : Fin (k + 1)) :
    slotKron s (1 : Matrix α α ℂ) (1 : Matrix (Fin k → α) (Fin k → α) ℂ) = 1 := by
  simp only [slotKron, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem slotKron_add_left (s : Fin (k + 1)) (K K' : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s (K + K') M = slotKron s K M + slotKron s K' M := by
  ext z w
  simp only [slotKron_apply, Matrix.add_apply, add_mul]

theorem slotKron_smul_left (s : Fin (k + 1)) (c : ℂ) (K : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s (c • K) M = c • slotKron s K M := by
  ext z w
  simp only [slotKron_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem slotKron_sub_left (s : Fin (k + 1)) (K K' : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s (K - K') M = slotKron s K M - slotKron s K' M := by
  ext z w
  simp only [slotKron_apply, Matrix.sub_apply, sub_mul]

theorem slotKron_add_right (s : Fin (k + 1)) (K : Matrix α β ℂ)
    (M M' : Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s K (M + M') = slotKron s K M + slotKron s K M' := by
  ext z w
  simp only [slotKron_apply, Matrix.add_apply, mul_add]

theorem slotKron_smul_right (s : Fin (k + 1)) (c : ℂ) (K : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    slotKron s K (c • M) = c • slotKron s K M := by
  ext z w
  simp only [slotKron_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **G8, slot split.** `⊗_r X_r = X_s ⊗ (⊗_{r ≠ s} X_r)`, with slot `s` split off by
`slotEquiv` (the plan's `reindex (slotEquiv s) (slotEquiv s) (X s ⊗ₖ prodOp (X ∘ s.succAbove))`). -/
theorem prodOp_split (X : Fin (k + 1) → Matrix α β ℂ) (s : Fin (k + 1)) :
    prodOp X = slotKron s (X s) (prodOp fun r => X (s.succAbove r)) := by
  ext z w
  simp only [slotKron_apply, prodOp_apply]
  exact Fin.prod_univ_succAbove (fun r => X r (z r) (w r)) s

/-- `prodOp_split` in the plan's literal form (`slotKron` unfolded). -/
theorem prodOp_split_reindex (X : Fin (k + 1) → Matrix α β ℂ) (s : Fin (k + 1)) :
    prodOp X =
      Matrix.reindex (slotEquiv α s) (slotEquiv β s) (X s ⊗ₖ prodOp (X ∘ s.succAbove)) :=
  prodOp_split X s

/-- The slot split, entrywise (UB A1 step 3). -/
theorem prodOp_apply_insertNth (X : Fin (k + 1) → Matrix α β ℂ) (s : Fin (k + 1)) (a : α) (b : β)
    (x : Fin k → α) (y : Fin k → β) :
    prodOp X (Fin.insertNth s a x) (Fin.insertNth s b y) =
      X s a b * prodOp (fun r => X (s.succAbove r)) x y := by
  rw [prodOp_split X s, slotKron_apply_insertNth]

/-- Replacing the factor in slot `s` by `K`. -/
theorem prodOp_update (X : Fin (k + 1) → Matrix α β ℂ) (s : Fin (k + 1)) (K : Matrix α β ℂ) :
    prodOp (Function.update X s K) = slotKron s K (prodOp fun r => X (s.succAbove r)) := by
  have h : (fun r => Function.update X s K (s.succAbove r)) = fun r => X (s.succAbove r) :=
    funext fun r => Function.update_of_ne (Fin.succAbove_ne s r) K X
  rw [prodOp_split (Function.update X s K) s, Function.update_self, h]

/-- A first register next to the slots: `((t, a), x) ↦ (t, Fin.insertNth s a x)`. Operators on
the target and port `s` (such as `|Ω⟩⟨Ω|_{𝒯ℐ_s}`) are reindexed along it. -/
def regSlotEquiv (γ α : Type*) (s : Fin (k + 1)) :
    (γ × α) × (Fin k → α) ≃ γ × (Fin (k + 1) → α) :=
  (Equiv.prodAssoc γ α (Fin k → α)).trans ((Equiv.refl γ).prodCongr (slotEquiv α s))

@[simp] theorem regSlotEquiv_apply (s : Fin (k + 1)) (p : (γ × α) × (Fin k → α)) :
    regSlotEquiv γ α s p = (p.1.1, Fin.insertNth s p.1.2 p.2) :=
  rfl

@[simp] theorem regSlotEquiv_symm_apply (s : Fin (k + 1)) (q : γ × (Fin (k + 1) → α)) :
    (regSlotEquiv γ α s).symm q = ((q.1, q.2 s), s.removeNth q.2) :=
  rfl

/-- **Kronecker reindexing** with a first register: `K ⊗ (A_s ⊗ M_ŝ) = (K ⊗ A)_{(𝒯, s)} ⊗ M_ŝ`.
With `tpow_split` this writes `U ⊗ Ū^{⊗(k+1)}` as `(U ⊗ Ū)` on the target and port `s`, next to
`Ū^{⊗k}` (UB L7 and B9b invariance of the Gram operators). -/
theorem kronecker_slotKron (K : Matrix γ γ' ℂ) (s : Fin (k + 1)) (A : Matrix α β ℂ)
    (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    K ⊗ₖ slotKron s A M =
      Matrix.reindex (regSlotEquiv γ α s) (regSlotEquiv γ' β s) ((K ⊗ₖ A) ⊗ₖ M) := by
  ext ⟨t, z⟩ ⟨t', w⟩
  simp only [Matrix.kronecker_apply, slotKron_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, regSlotEquiv_symm_apply, mul_assoc]

/-! ### Marginals: the partial trace of one slot -/

/-- Trace out slot `s`: `partialTraceSlot s K x y = ∑ a, K (insertNth s a x) (insertNth s a y)`.
The marginal of `σ_k` on the other `k` registers (W4.4, `sigmaW_marginal`). -/
def partialTraceSlot [Fintype α] (s : Fin (k + 1))
    (K : Matrix (Fin (k + 1) → α) (Fin (k + 1) → α) ℂ) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  Matrix.of fun x y => ∑ a, K (Fin.insertNth s a x) (Fin.insertNth s a y)

@[simp] theorem partialTraceSlot_apply [Fintype α] (s : Fin (k + 1))
    (K : Matrix (Fin (k + 1) → α) (Fin (k + 1) → α) ℂ) (x y : Fin k → α) :
    partialTraceSlot s K x y = ∑ a, K (Fin.insertNth s a x) (Fin.insertNth s a y) :=
  rfl

theorem partialTraceSlot_slotKron [Fintype α] (s : Fin (k + 1)) (K : Matrix α α ℂ)
    (M : Matrix (Fin k → α) (Fin k → α) ℂ) :
    partialTraceSlot s (slotKron s K M) = K.trace • M := by
  ext x y
  simp only [partialTraceSlot_apply, slotKron_apply_insertNth, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

/-- **G8, partial trace of a slot.** `Tr_s (⊗_r X_r) = Tr (X_s) · ⊗_{r ≠ s} X_r`. -/
theorem partialTraceSlot_prodOp [Fintype α] (X : Fin (k + 1) → Matrix α α ℂ) (s : Fin (k + 1)) :
    partialTraceSlot s (prodOp X) = (X s).trace • prodOp fun r => X (s.succAbove r) := by
  rw [prodOp_split X s, partialTraceSlot_slotKron]

/-- `partialTraceSlot_prodOp`, entrywise. -/
theorem sum_prodOp_apply_insertNth [Fintype α] (X : Fin (k + 1) → Matrix α α ℂ)
    (s : Fin (k + 1)) (x y : Fin k → α) :
    ∑ a, prodOp X (Fin.insertNth s a x) (Fin.insertNth s a y) =
      (X s).trace * prodOp (fun r => X (s.succAbove r)) x y := by
  have h := congrFun (congrFun (partialTraceSlot_prodOp X s) x) y
  simpa only [partialTraceSlot_apply, Matrix.smul_apply, smul_eq_mul] using h

theorem trace_partialTraceSlot [Fintype α] (s : Fin (k + 1))
    (K : Matrix (Fin (k + 1) → α) (Fin (k + 1) → α) ℂ) :
    (partialTraceSlot s K).trace = K.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceSlot_apply]
  rw [sum_insertNth s (fun z => K z z), Finset.sum_comm]

theorem trace_slotKron [Fintype α] (s : Fin (k + 1)) (K : Matrix α α ℂ)
    (M : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (slotKron s K M).trace = K.trace * M.trace := by
  rw [← trace_partialTraceSlot s, partialTraceSlot_slotKron, Matrix.trace_smul, smul_eq_mul]

/-! ### The line derivative (G8) -/

/-- `prodOp` with the factor in slot `s` replaced by `K`, entrywise. -/
theorem prodOp_update_apply (X : Fin k → Matrix α β ℂ) (s : Fin k) (K : Matrix α β ℂ)
    (x : Fin k → α) (y : Fin k → β) :
    prodOp (Function.update X s K) x y =
      K (x s) (y s) * ∏ r ∈ Finset.univ.erase s, X r (x r) (y r) := by
  rw [prodOp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun r hr => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- **G8, line derivative.** The entries of `⊗_s (X_s + ε H_s)` have the derivative
`∑_s (⊗_{r} (X with H_s in slot s))` at `ε = 0`; for a tensor power this is
`∑_s slotKron s H (tpow k τ)` (`prodOp_update_const`). Used in UB B7 (the block identity) and
B9a step 4 (differentiating `[σ_N, (τ + εH)^{⊗N}] = 0`). -/
theorem hasDerivAt_prodOp_apply (X H : Fin k → Matrix α β ℂ) (x : Fin k → α) (y : Fin k → β) :
    HasDerivAt (fun ε : ℝ => prodOp (fun s => X s + ε • H s) x y)
      (∑ s, prodOp (Function.update X s (H s)) x y) 0 := by
  -- each factor `ε ↦ X_s(x_s, y_s) + ε H_s(x_s, y_s)` has derivative `H_s(x_s, y_s)`
  have hf : ∀ s ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun ε : ℝ => (X s + ε • H s) (x s) (y s)) (H s (x s) (y s)) 0 := by
    intro s _
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (H s (x s) (y s))).const_add
      (X s (x s) (y s))
    simpa only [Matrix.add_apply, Matrix.smul_apply, one_smul] using h1
  -- the product rule for a finite product of scalar functions
  show HasDerivAt (fun ε : ℝ => ∏ s, (X s + ε • H s) (x s) (y s)) _ 0
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv (Finset.sum_congr rfl fun s _ => ?_)
  rw [prodOp_update_apply]
  simp only [zero_smul, add_zero, smul_eq_mul]
  exact mul_comm _ _

/-- **G8, line derivative of a tensor power** (the plan's `hasDerivAt_tpow_entry`). -/
theorem hasDerivAt_tpow_entry (τ H : Matrix α β ℂ) (x : Fin k → α) (y : Fin k → β) :
    HasDerivAt (fun ε : ℝ => ∏ s, (τ + ε • H) (x s) (y s))
      (∑ s, H (x s) (y s) * ∏ r ∈ Finset.univ.erase s, τ (x r) (y r)) 0 := by
  have h := hasDerivAt_prodOp_apply (fun _ : Fin k => τ) (fun _ => H) x y
  simp only [prodOp_update_apply] at h
  exact h

/-! ### Types of words -/

/-- The type of the word `x : Fin k → α` at the letter `a`: the number of slots carrying `a`
(the plan's `n_a(x)`, UB §2.6 B9a step 2). -/
def typeCount [DecidableEq α] (a : α) (x : Fin k → α) : ℕ :=
  (Finset.univ.filter fun s => x s = a).card

theorem typeCount_le [DecidableEq α] (a : α) (x : Fin k → α) : typeCount a x ≤ k := by
  simpa [typeCount] using Finset.card_filter_le Finset.univ (fun s => x s = a)

/-- A product over the slots depends only on the type of the word:
`∏_s f (x s) = ∏_a f(a)^{n_a(x)}` (so `(D^{⊗k})_{xx}` for diagonal `D`, UB §2.6 B9a step 3). -/
theorem prod_comp_eq_prod_pow_typeCount [Fintype α] [DecidableEq α] (f : α → ℂ)
    (x : Fin k → α) : ∏ s, f (x s) = ∏ a, f a ^ typeCount a x := by
  rw [← Finset.prod_fiberwise' Finset.univ x f]
  exact Finset.prod_congr rfl fun a _ => Finset.prod_const _

/-- The type of a word of length `k` has total weight `k`. -/
theorem sum_typeCount [Fintype α] [DecidableEq α] (x : Fin k → α) :
    ∑ a, typeCount a x = k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Permuting the slots does not change the type. -/
theorem typeCount_comp_perm [DecidableEq α] (a : α) (x : Fin k → α) (π : Equiv.Perm (Fin k)) :
    typeCount a (x ∘ π) = typeCount a x := by
  simp only [typeCount, Finset.card_filter, Function.comp_apply]
  exact Fintype.sum_equiv π _ _ fun _ => rfl

/-! ### Norms -/

theorem norm_slotKron_le [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Fin (k + 1)) (K : Matrix α β ℂ) (M : Matrix (Fin k → α) (Fin k → β) ℂ) :
    ‖slotKron s K M‖ ≤ ‖K‖ * ‖M‖ := by
  rw [slotKron, TC.norm_reindex]
  exact TC.norm_kronecker_le K M

/-- No registers: the `1 × 1` product operator (all entries `1`) has norm at most `1` (Schur test
with one entry in every row and column). -/
private theorem norm_prodOp_fin_zero_le [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Fin 0 → Matrix α β ℂ) : ‖prodOp X‖ ≤ 1 := by
  have he : ∀ x y, ‖prodOp X x y‖ = 1 := fun x y => by simp
  have hR : ∀ x, ∑ y, ‖prodOp X x y‖ ≤ 1 := fun x =>
    (Fintype.sum_unique _).trans_le (he x _).le
  have hC : ∀ y, ∑ x, ‖prodOp X x y‖ ≤ 1 := fun y =>
    (Fintype.sum_unique _).trans_le (he _ y).le
  have h := TC.norm_le_schur (prodOp X) hR hC
  rwa [mul_one, Real.sqrt_one] at h

/-- The operator norm of a product operator is at most the product of the norms (equality
holds, but is not needed). -/
theorem norm_prodOp_le [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Fin k → Matrix α β ℂ) : ‖prodOp X‖ ≤ ∏ s, ‖X s‖ := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact norm_prodOp_fin_zero_le X
  | succ n ih =>
    rw [prodOp_split X 0, Fin.prod_univ_succAbove (fun s => ‖X s‖) 0]
    exact (norm_slotKron_le 0 (X 0) _).trans
      (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

/-! ### Tensor powers -/

theorem tpow_apply (X : Matrix α β ℂ) (x : Fin k → α) (y : Fin k → β) :
    tpow k X x y = ∏ s, X (x s) (y s) :=
  rfl

theorem tpow_mul [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) :
    tpow k X * tpow k Y = tpow k (X * Y) :=
  prodOp_mul _ _

theorem tpow_conjTranspose (X : Matrix α β ℂ) : (tpow k X)ᴴ = tpow k Xᴴ :=
  prodOp_conjTranspose _

theorem tpow_one [DecidableEq α] : tpow k (1 : Matrix α α ℂ) = 1 :=
  prodOp_one

theorem tpow_diagonal [DecidableEq α] (D : α → ℂ) :
    tpow k (diagonal D) = diagonal fun x => ∏ s, D (x s) :=
  prodOp_diagonal _

/-- `(U X Uᴴ)^{⊗k} = U^{⊗k} X^{⊗k} (U^{⊗k})ᴴ` (W4.5, `sigmaW_commute_tpow`). -/
theorem tpow_conj [Fintype α] (U : Matrix β α ℂ) (X : Matrix α α ℂ) :
    tpow k (U * X * Uᴴ) = tpow k U * tpow k X * (tpow k U)ᴴ :=
  prodOp_conj _ _

theorem tpow_mem_unitary [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ unitary (Matrix α α ℂ)) :
    tpow k U ∈ unitary (Matrix (Fin k → α) (Fin k → α) ℂ) :=
  prodOp_mem_unitary fun _ => hU

theorem trace_tpow [Fintype α] (X : Matrix α α ℂ) : (tpow k X).trace = X.trace ^ k := by
  simp only [tpow, trace_prodOp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `X^{⊗(k+1)} = X_s ⊗ X^{⊗k}_ŝ`. -/
theorem tpow_split (X : Matrix α β ℂ) (s : Fin (k + 1)) :
    tpow (k + 1) X = slotKron s X (tpow k X) :=
  prodOp_split _ s

/-- The summands of the line derivative of a tensor power: `H` in slot `s`, `τ` elsewhere. -/
theorem prodOp_update_const (τ H : Matrix α β ℂ) (s : Fin (k + 1)) :
    prodOp (Function.update (fun _ : Fin (k + 1) => τ) s H) = slotKron s H (tpow k τ) :=
  prodOp_update _ s H

theorem tpow_isHermitian {X : Matrix α α ℂ} (h : X.IsHermitian) : (tpow k X).IsHermitian :=
  prodOp_isHermitian fun _ => h

theorem tpow_posSemidef [Fintype α] {X : Matrix α α ℂ} (h : X.PosSemidef) :
    (tpow k X).PosSemidef :=
  prodOp_posSemidef fun _ => h

/-- `τ^{⊗k} ≻ 0` for `τ ≻ 0` (W4.2). -/
theorem tpow_posDef [Fintype α] {X : Matrix α α ℂ} (h : X.PosDef) : (tpow k X).PosDef :=
  prodOp_posDef fun _ => h

/-- `prodOp_apply_insertNth` for a tensor power. -/
theorem tpow_apply_insertNth (X : Matrix α β ℂ) (s : Fin (k + 1)) (a : α) (b : β)
    (x : Fin k → α) (y : Fin k → β) :
    tpow (k + 1) X (Fin.insertNth s a x) (Fin.insertNth s b y) = X a b * tpow k X x y :=
  prodOp_apply_insertNth _ s a b x y

/-- The entries of a tensor power are invariant under permuting the slots of both words (W4.3,
`sigmaW_perm`). -/
theorem tpow_apply_comp_perm (X : Matrix α β ℂ) (π : Equiv.Perm (Fin k)) (x : Fin k → α)
    (y : Fin k → β) : tpow k X (x ∘ π) (y ∘ π) = tpow k X x y :=
  prodOp_apply_comp_perm _ π x y

/-- The slot marginal of a tensor power (W4.4, `sigmaW_marginal`). -/
theorem partialTraceSlot_tpow [Fintype α] (X : Matrix α α ℂ) (s : Fin (k + 1)) :
    partialTraceSlot s (tpow (k + 1) X) = X.trace • tpow k X :=
  partialTraceSlot_prodOp _ s

/-- **G8, line derivative of a tensor power, slot form** (UB B7 and B9a step 4):
`d/dε (τ + εH)^{⊗(k+1)} |_{ε=0} = ∑_s H_s ⊗ τ^{⊗k}_ŝ`, entrywise. -/
theorem hasDerivAt_tpow_apply (τ H : Matrix α β ℂ) (x : Fin (k + 1) → α)
    (y : Fin (k + 1) → β) :
    HasDerivAt (fun ε : ℝ => tpow (k + 1) (τ + ε • H) x y)
      (∑ s, slotKron s H (tpow k τ) x y) 0 := by
  have h := hasDerivAt_prodOp_apply (fun _ : Fin (k + 1) => τ) (fun _ => H) x y
  simpa only [prodOp_update_const] using h

end

end Indefinite.UB
