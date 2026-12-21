import Indefinite.OrdinaryCircuit
import Indefinite.OTPairs
import Indefinite.OTParams
import ICO.EmbeddingChannels

/-!
# Proposition 13 blueprint: the circuit (Fig. `collision`)

Registers: the query slot `x : Fin d`, the list `j : Fin r → Fin d` and one address per call
`α : Fin t → Fin r`; the workspace is `OTMem d r t = (Fin r → Fin d) × (Fin t → Fin r)`.

One run of the test (`otTest`):
1. prepare `|0⟩` in the slot, a uniformly random list `j` (classical outcome of the preparation
   instrument), and the uniform superposition of addresses;
2. for `s = 0, …, t-1`: swap the slot with list entry `α_s` (`CSWAP_s`), call the first or the
   second box with probability `1/2` each (a fair coin, realized as an instrument with two
   outcomes `(1/√2) CSWAP_s`), and swap back;
3. measure the address register with the effect `E = min(Z, 1)` (`Z` the collision operator) and
   discard everything; the outcome `true` means "collision found".
`otRep thr m c` runs the test `m` times, counts the accepting runs (starting from `c`), and
answers `true` iff at least `thr` runs accepted.  `otTree d p` is the final circuit.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.InstrumentCompression

namespace Indefinite
namespace OrdTest

noncomputable section

/-- The number of calls of `m` runs, written so that the budget of `otRep` is definitional. -/
def otRepBudget (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => otRepBudget t k + (List.finRange t).length

/-- `otRepBudget t m = m t`. -/
theorem otRepBudget_eq (t m : ℕ) : otRepBudget t m = m * t := by
  induction m with
  | zero => simp [otRepBudget]
  | succ k ih =>
    simp only [otRepBudget, ih, List.length_finRange]
    ring

/-- The output preparation `|b⟩` (from the trivial system). -/
def otOutKraus (b : Bool) : Unit → Matrix Bool PUnit.{1} ℂ :=
  fun _ o _ => if o = b then 1 else 0

/-- Completeness of `otOutKraus`. -/
theorem otOut_complete (b : Bool) : ∑ i, (otOutKraus b i)ᴴ * otOutKraus b i = 1 := by
  ext a c
  cases b <;> simp [otOutKraus, Matrix.sum_apply, Matrix.mul_apply]

/-- Prepare the answer `b`. -/
def otOutChannel (b : Bool) : Channel PUnit.{1} Bool :=
  ICO.EmbeddingChannels.krausChannel (otOutKraus b) (otOut_complete b)

section Registers

variable (d r t : ℕ)

/-- The workspace: the list `j` and the addresses `α`. -/
abbrev OTMem := (Fin r → Fin d) × (Fin t → Fin r)

/-- The whole register: slot, list, addresses. -/
abbrev OTReg := Fin d × OTMem d r t

/-- The basis permutation of `CSWAP_s`: exchange the slot with list entry `α_s`. -/
def otSwap (s : Fin t) (u : OTReg d r t) : OTReg d r t :=
  (u.2.1 (u.2.2 s), (Function.update u.2.1 (u.2.2 s) u.1, u.2.2))

/-- The permutation matrix of `CSWAP_s`. -/
def otSwapMat (s : Fin t) : Matrix (OTReg d r t) (OTReg d r t) ℂ :=
  fun u u' => if u' = otSwap d r t s u then 1 else 0

/-- `otSwap s` is an involution. -/
private lemma otSwap_otSwap (s : Fin t) (u : OTReg d r t) :
    otSwap d r t s (otSwap d r t s u) = u := by
  obtain ⟨x, j, α⟩ := u
  simp only [otSwap, Function.update_self, Function.update_idem, Function.update_eq_self]

/-- `CSWAP_s` is a self-adjoint involution (`otSwap s` is an involution). -/
theorem otSwapMat_unitary (s : Fin t) :
    (otSwapMat d r t s)ᴴ = otSwapMat d r t s ∧ otSwapMat d r t s * otSwapMat d r t s = 1 := by
  have hinv := otSwap_otSwap d r t s
  have hiff : ∀ u u' : OTReg d r t, u' = otSwap d r t s u ↔ u = otSwap d r t s u' := by
    intro u u'
    constructor
    · rintro rfl
      exact (hinv u).symm
    · rintro rfl
      exact (hinv u').symm
  refine ⟨?_, ?_⟩
  · ext u u'
    simp only [Matrix.conjTranspose_apply, otSwapMat]
    by_cases h : u = otSwap d r t s u'
    · rw [if_pos h, if_pos ((hiff u u').mpr h), star_one]
    · rw [if_neg h, if_neg (show ¬ u' = otSwap d r t s u from fun h' => h ((hiff u u').mp h')),
        star_zero]
  · ext u u''
    simp only [Matrix.mul_apply, otSwapMat, Matrix.one_apply]
    rw [Finset.sum_eq_single_of_mem (otSwap d r t s u) (Finset.mem_univ _)]
    · rw [if_pos rfl, one_mul, hinv]
      by_cases h : u = u''
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    · intro b _ hb
      rw [if_neg hb, zero_mul]

/-- Completeness of the coin instrument and of the swap-back instrument. -/
theorem otSwap_instr_complete (s : Fin t) :
    (∑ _b : Bool, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s)ᴴ *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s) = 1) ∧
      (∑ _u : Unit, (otSwapMat d r t s)ᴴ * otSwapMat d r t s = 1) := by
  obtain ⟨h1, h2⟩ := otSwapMat_unitary d r t s
  have hs : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_bool, Matrix.conjTranspose_smul, hs, h1, Matrix.smul_mul, Matrix.mul_smul,
      h2, smul_smul, hc, ← add_smul]
    norm_num
  · rw [Fintype.sum_unique, h1, h2]

/-- Swap the slot with entry `α_s` and toss a fair coin (two outcomes `(1/√2) CSWAP_s`). -/
def otCoinInstr (s : Fin t) : Instrument (OTReg d r t) (OTReg d r t) Bool where
  op _ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s
  complete := (otSwap_instr_complete d r t s).1

/-- Swap back. -/
def otUnswapInstr (s : Fin t) : Instrument (OTReg d r t) (OTReg d r t) Unit where
  op _ := otSwapMat d r t s
  complete := (otSwap_instr_complete d r t s).2

/-- Preparation with outcome the random list `j`: `|0⟩ ⊗ |j⟩ ⊗ Σ_α |α⟩ / √(r^t d^r)`. -/
def otPrepOp [NeZero d] (j : Fin r → Fin d) : Matrix (OTReg d r t) PUnit.{1} ℂ :=
  fun u _ => if u.1 = 0 ∧ u.2.1 = j then
    (((Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ : ℝ) : ℂ) else 0

/-- Completeness of the preparation (`d^r` lists, `r^t` address strings). -/
theorem otPrep_complete [NeZero d] [NeZero r] :
    ∑ j : Fin r → Fin d, (otPrepOp d r t j)ᴴ * otPrepOp d r t j = 1 := by
  have hpos : (0 : ℝ) < (r : ℝ) ^ t * (d : ℝ) ^ r := by
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  ext a b
  cases a
  cases b
  rw [Matrix.sum_apply, Matrix.one_apply_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, otPrepOp]
  generalize hc : (Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ = c
  have hcc : c * c * ((r : ℝ) ^ t * (d : ℝ) ^ r) = 1 := by
    rw [← hc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hcc' := congrArg (fun x : ℝ => (x : ℂ)) hcc
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one] at hcc'
  have hterm : ∀ (j : Fin r → Fin d) (u : OTReg d r t),
      star (if u.1 = 0 ∧ u.2.1 = j then ((c : ℝ) : ℂ) else 0) *
          (if u.1 = 0 ∧ u.2.1 = j then ((c : ℝ) : ℂ) else 0) =
        if u.2.1 = j then (if u.1 = 0 then ((c * c : ℝ) : ℂ) else 0) else 0 := by
    intro j u
    by_cases h1 : u.1 = 0 <;> by_cases h2 : u.2.1 = j <;> simp [h1, h2]
  simp only [hterm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linear_combination hcc'

/-- The preparation instrument. -/
def otPrepInstr [NeZero d] [NeZero r] : Instrument PUnit.{1} (OTReg d r t) (Fin r → Fin d) where
  op := otPrepOp d r t
  complete := otPrep_complete d r t

/-- An operator on the address register, extended by the identity on slot and list. -/
def otLiftAddr (E : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    Matrix (OTReg d r t) (OTReg d r t) ℂ :=
  fun u u' => if u.1 = u'.1 ∧ u.2.1 = u'.2.1 then E u.2.2 u'.2.2 else 0

/-- Measure-and-discard: outcome `(true, k)` has operator `⟨k| √E`, outcome `(false, k)` has
operator `⟨k| √(1 - E)` (lifted from the address register), `E = min(Z, 1)`. -/
def otMeasOp (bk : Bool × OTReg d r t) : Matrix PUnit.{1} (OTReg d r t) ℂ :=
  fun _ u => (if bk.1 then otLiftAddr d r t (cfc otSqrtClamp (otZ r t))
    else otLiftAddr d r t (cfc otSqrtCo (otZ r t))) bk.2 u

/-- A sum over the register whose terms vanish unless slot and list agree with those of `u`
reduces to a sum over the addresses. -/
private lemma otSum_collapse (u : OTReg d r t) (f : OTReg d r t → ℂ)
    (hf : ∀ u' : OTReg d r t, ¬ (u.1 = u'.1 ∧ u.2.1 = u'.2.1) → f u' = 0) :
    ∑ u', f u' = ∑ α : Fin t → Fin r, f (u.1, (u.2.1, α)) := by
  have h1 : ∀ x ∈ (Finset.univ : Finset (Fin d)), x ≠ u.1 →
      ∑ m : OTMem d r t, f (x, m) = 0 := fun x _ hx =>
    Finset.sum_eq_zero fun m _ => hf _ fun h => hx h.1.symm
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin r → Fin d)), j ≠ u.2.1 →
      ∑ α : Fin t → Fin r, f (u.1, (j, α)) = 0 := fun j _ hj =>
    Finset.sum_eq_zero fun α _ => hf _ fun h => hj h.2.symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _) h1,
    Fintype.sum_prod_type, Finset.sum_eq_single_of_mem u.2.1 (Finset.mem_univ _) h2]

/-- The lift commutes with the adjoint. -/
private lemma otLiftAddr_conjTranspose (E : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    (otLiftAddr d r t E)ᴴ = otLiftAddr d r t Eᴴ := by
  ext u u'
  simp only [Matrix.conjTranspose_apply, otLiftAddr]
  by_cases h : u.1 = u'.1 ∧ u.2.1 = u'.2.1
  · rw [if_pos (And.intro h.1.symm h.2.symm), if_pos h]
  · rw [if_neg (show ¬ (u'.1 = u.1 ∧ u'.2.1 = u.2.1) from fun h' => h ⟨h'.1.symm, h'.2.symm⟩),
      if_neg h, star_zero]

/-- The lift is multiplicative. -/
private lemma otLiftAddr_mul (E F : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    otLiftAddr d r t E * otLiftAddr d r t F = otLiftAddr d r t (E * F) := by
  ext ⟨x, j, α⟩ ⟨x'', j'', α''⟩
  rw [Matrix.mul_apply, otSum_collapse d r t (x, (j, α))]
  · by_cases h : x = x'' ∧ j = j''
    · obtain ⟨rfl, rfl⟩ := h
      simp [otLiftAddr, Matrix.mul_apply]
    · simp [otLiftAddr, h]
  · rintro ⟨x', j', α'⟩ hu'
    simp only [otLiftAddr]
    rw [if_neg hu', zero_mul]

/-- The lift is additive. -/
private lemma otLiftAddr_add (E F : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    otLiftAddr d r t E + otLiftAddr d r t F = otLiftAddr d r t (E + F) := by
  ext u u'
  simp only [Matrix.add_apply, otLiftAddr]
  split_ifs <;> simp

/-- The lift is unital. -/
private lemma otLiftAddr_one :
    otLiftAddr d r t (1 : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) = 1 := by
  ext ⟨x, j, α⟩ ⟨x', j', α'⟩
  simp only [otLiftAddr, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : j = j' <;> by_cases h3 : α = α' <;> simp [h1, h2, h3]

/-- Rows of a matrix: `Σ_k |k⟩⟨k| X` read as one-row operators `⟨k| X`. -/
private lemma otRow_sum (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ∑ k : OTReg d r t, (Matrix.of fun (_ : PUnit.{1}) (u : OTReg d r t) => X k u)ᴴ *
      Matrix.of (fun (_ : PUnit.{1}) (u : OTReg d r t) => X k u) = Xᴴ * X := by
  ext u u'
  simp [Matrix.sum_apply, Matrix.mul_apply]

/-- Completeness of the final measurement (`otMeas_roots`, `Z` Hermitian, and the lift is a
unital `*`-homomorphism). -/
theorem otMeas_complete :
    ∑ bk : Bool × OTReg d r t, (otMeasOp d r t bk)ᴴ * otMeasOp d r t bk = 1 := by
  obtain ⟨h1, h2⟩ := otMeas_roots (otZ_posSemidef (r := r) t).isHermitian
  have e1 : ∑ k : OTReg d r t, (otMeasOp d r t (true, k))ᴴ * otMeasOp d r t (true, k) =
      (otLiftAddr d r t (cfc otSqrtClamp (otZ r t)))ᴴ *
        otLiftAddr d r t (cfc otSqrtClamp (otZ r t)) :=
    otRow_sum d r t (otLiftAddr d r t (cfc otSqrtClamp (otZ r t)))
  have e2 : ∑ k : OTReg d r t, (otMeasOp d r t (false, k))ᴴ * otMeasOp d r t (false, k) =
      (otLiftAddr d r t (cfc otSqrtCo (otZ r t)))ᴴ * otLiftAddr d r t (cfc otSqrtCo (otZ r t)) :=
    otRow_sum d r t (otLiftAddr d r t (cfc otSqrtCo (otZ r t)))
  rw [Fintype.sum_prod_type, Fintype.sum_bool, e1, e2, otLiftAddr_conjTranspose,
    otLiftAddr_conjTranspose, otLiftAddr_mul, otLiftAddr_mul, h1, h2, otLiftAddr_add,
    add_sub_cancel, otLiftAddr_one]

/-- The final measurement. -/
def otMeasInstr : Instrument (OTReg d r t) PUnit.{1} (Bool × OTReg d r t) where
  op := otMeasOp d r t
  complete := otMeas_complete d r t

open ICO.BudgetQueryTree in
/-- The calls for the address positions `l` (in order), followed by `T`. -/
def otCalls {q : ℕ} : (l : List (Fin t)) → Tree (OTReg d r t) Bool q (OTReg d r t) →
    Tree (OTReg d r t) Bool (q + l.length) (OTReg d r t)
  | [], T => T
  | s :: l, T => .node (otCoinInstr d r t s) (fun b =>
      .query b (.node (otUnswapInstr d r t s) (fun _ => otCalls l T)))

open ICO.BudgetQueryTree in
/-- One run of the test, continued by `cont` on its outcome. -/
def otTest [NeZero d] [NeZero r] {q : ℕ} (cont : Bool → Tree (OTReg d r t) Bool q PUnit.{1}) :
    Tree (OTReg d r t) Bool (q + (List.finRange t).length) PUnit.{1} :=
  .node (otPrepInstr d r t) (fun _ => otCalls d r t (List.finRange t)
    (.node (otMeasInstr d r t) (fun bk => cont bk.1)))

open ICO.BudgetQueryTree in
/-- `k` more runs, `c` accepting runs so far; answer `true` iff at least `thr` runs accept. -/
def otRep [NeZero d] [NeZero r] (thr : ℕ) :
    (k : ℕ) → ℕ → Tree (OTReg d r t) Bool (otRepBudget t k) PUnit.{1}
  | 0, c => .stop (otOutChannel (decide (thr ≤ c)))
  | k + 1, c => otTest d r t (fun b => otRep thr k (c + if b then 1 else 0))

end Registers

/-- The circuit of Proposition 13. -/
def otTree (d : ℕ) [NeZero d] (p : ℝ) :
    ICO.BudgetQueryTree.Tree (Fin d × OTMem d (otR d) (otT d p)) Bool
      (otRepBudget (otT d p) otReps) PUnit.{1} :=
  otRep d (otR d) (otT d p) (otThr d) otReps 0

end

end OrdTest
end Indefinite
