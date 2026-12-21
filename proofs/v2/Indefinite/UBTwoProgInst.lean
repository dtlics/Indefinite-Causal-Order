import Indefinite.UBCrossing
import Indefinite.UBCentered
import Indefinite.UBDeltaBound

/-!
# Instantiating the two-program algebra (`UBTwoProgInst`)

Upper-bound track, wave 3.

**Paper.**
* Section 4.2–4.3 (`sections/ports.tex`, proof of Theorem 5 `thm:ub-three-batch`):
  `M = E_B[(I + Z) W f(X) S p(X) T]` (`eq:upper-M`), with `I + Z = √G_B p(D)`, `X = U† D U`,
  `S = J T†` and `W = Λ_A† U`.  Applying Lemma 11 (`lem:upper-crossing`) to `D` and `D Π / a_B`
  together with `eq:upper-centered` (`‖E_B D²‖ = O(a_B²)`, `‖E_B Z‖ = O(a_B³)`,
  `‖Z T_B‖ = O(a_B)`) yields `‖Δ T_B‖ = ‖Δ Π‖ = O(a_A a_B)`, `‖E_B Δ‖ = ‖Π Δ Π‖ = O(a_A a_B²)`
  and, since `a_B ≤ a_A`, `‖M − V‖ ≤ ‖E_B Z‖ + ‖E_B Δ‖ + ‖Z T_B‖ ‖Δ T_B‖ = O(a_A a_B²)`.
* Appendix G.3–G.4 (`sections/decoder.tex`, `app:two-programs`, `app:crossing-final`):
  `E_B[√G_B p(D) (W₂ f(X₂) J₂)(T₁† p(X₁) T₁)] = M` after identifying the two `A` program spaces;
  `Π X Π = 0`, `X Π = U† (D Π) U` and `‖D Π‖ = ‖D T_B‖ = O(a_B)`.

**Plan.**  Tier C outline Part 5.5, row `UBTwoProgInst` (`‖ΔΠ‖ ≤ 31.1 a_A a_B`,
`‖ΠΔΠ‖ ≤ 125.6 a_A a_B²`; imports `UBCrossing`, `UBCentered`, `UBDeltaBound`; no Part 4 resolution
changes this module).  Source plan upper-bound outline Part 5.2 module 22 (`twoProgOf`, field
lemmas, `Mop`, `Mop_sub_stine`), §1.1 D10–D15, Table 1.4 (`δ ≤ 3770 a_A a_B²`) and §2.8 E13/E14.
Consumers: `UBRouteZeroLift` (and through it `UBRouteZero` and `UBThreeBatchTheorem`).

## Layout and conventions

* `m = m' + 1` (`a_A = d²/(m'+1)`) and `N = N' + 1` (`a_B = aB d N' = d²/(N'+1)`).  `[NeZero d]`
  excludes `d = 0`; `d = 1`, `m' = 0` and `N' = 0` are allowed wherever the parameter bounds hold.
* `BReg d N' = ℐ_B × 𝒪_B` holds the `B` program registers (UB D10: calls commute with the algebra).
  The `TwoProg` spaces are `𝒮 = Fin d × BReg d N'`, `𝒦 = AReg d m' I × BReg d N'` and
  `𝒪 = (Fin d × I) × BReg d N'`, matching `UBCrossing` with external register `𝒳 = BReg d N'`.
* `liftB K` lifts `K` on `α × ℐ_B` to `α × BReg d N'` as the identity on `𝒪_B`.  `bPrep α d N'`
  appends `|prog_N⟩` (for `α = Fin d`, `(middleData d N').progHat` up to `bAssoc`), so
  `bPrep * bPrepᴴ = 1 ⊗ bProj` gives `Pis`, `Pik`, `Pio`, and `bPrepᴴ * liftB Y * bPrep = E_B Y`.
* `Mop d m' N' A : Matrix (Fin d × I) (Fin d) ℂ` is defined directly via `(middleData d N').expect`
  so `UBRouteZeroLift`/`UBRouteZero` need neither `d² ≤ m' + 1` nor `hA`.  `Mop_eq_sqrtGram_split`
  gives the Appendix G.3 form with `crossXacc`, and `Mop_eq_twoProg` connects to `UBDeltaBound`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### The `B` program registers `ℬ = ℐ_B × 𝒪_B` and lifting from `ℐ_B` -/

/-- Accessible registers of the `B` program, `ℬ = ℐ_B × 𝒪_B` (`N = N' + 1`; UB D10). -/
abbrev BReg (d N' : ℕ) : Type :=
  (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)

namespace UBTwoProgInstAux

/-- Fast one-step `DecidableEq` for `BReg d N'` (avoids `synthInstance.maxSize` in nested products). -/
instance instDecidableEqBReg (d N' : ℕ) : DecidableEq (BReg d N') :=
  inferInstanceAs (DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)))

private def midLiftEquiv (α E X : Type*) : (α × X) × E ≃ (α × E) × X where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem midLift_eq_reindex (E : Type*) [DecidableEq E] {α α' X X' : Type*}
    (K : Matrix (α' × X') (α × X) ℂ) :
    midLift E K =
      Matrix.reindex (midLiftEquiv α' E X') (midLiftEquiv α E X) (K ⊗ₖ (1 : Matrix E E ℂ)) := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp [midLiftEquiv, midLift_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

/-- `cfc` commutes with `midLift E` (reindexing of `· ⊗ₖ 1_E`). -/
theorem cfc_midLift (E : Type*) [Fintype E] [DecidableEq E] {α X : Type*} [Fintype α]
    [DecidableEq α] [Fintype X] [DecidableEq X] (g : ℝ → ℝ) (K : Matrix (α × X) (α × X) ℂ) :
    cfc g (midLift E K) = midLift E (cfc g K) := by
  rw [midLift_eq_reindex, midLift_eq_reindex, TC.cfc_reindex, TC.cfc_kronecker_one]

/-- `1 − A ⊗ 1 = (1 − A) ⊗ 1`. -/
theorem one_sub_kronecker_one {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) :
    (1 : Matrix (α × β) (α × β) ℂ) - A ⊗ₖ (1 : Matrix β β ℂ) =
      (1 - A) ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  by_cases ha : a = c <;> by_cases hb : b = e <;> simp [ha, hb]

/-- Reorder `((Fin d × ℐ_B) × 𝒪_B) × I` as `(Fin d × I) × BReg d N'`. -/
def zopRowEquiv (d N' : ℕ) (I : Type*) :
    ((Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) × I ≃
      (Fin d × I) × BReg d N' where
  toFun p := ((p.1.1.1, p.2), (p.1.1.2, p.1.2))
  invFun q := (((q.1.1, q.2.1), q.2.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

end UBTwoProgInstAux

/-- Associator `(α × ℐ_B) × 𝒪_B ≃ α × ℬ`, grouping `ℬ = ℐ_B × 𝒪_B`. -/
def bAssoc (α : Type*) (d N' : ℕ) :
    (α × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d) ≃ α × BReg d N' :=
  Equiv.prodAssoc α (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d)

/-- Lift `K` on `α × ℐ_B` to `α × ℬ`, acting as the identity on the outgoing `B` ports `𝒪_B`. -/
def liftB {d N' : ℕ} {α α' : Type*}
    (K : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    Matrix (α' × BReg d N') (α × BReg d N') ℂ :=
  Matrix.reindex (bAssoc α' d N') (bAssoc α d N')
    (K ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ))

section LiftB

variable {d N' : ℕ}

@[simp] theorem liftB_apply {α α' : Type*}
    (K : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ)
    (a' : α') (x' o' : Fin (N' + 1) → Fin d) (a : α) (x o : Fin (N' + 1) → Fin d) :
    liftB K (a', (x', o')) (a, (x, o)) = if o' = o then K (a', x') (a, x) else 0 := by
  show K (a', x') (a, x) * (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ) o' o = _
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem liftB_conjTranspose {α α' : Type*}
    (K : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    (liftB K)ᴴ = liftB Kᴴ := by
  rw [liftB, liftB, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem liftB_isHermitian {α : Type*}
    {K : Matrix (α × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ}
    (hK : K.IsHermitian) : (liftB K).IsHermitian := by
  show (liftB K)ᴴ = liftB K; rw [liftB_conjTranspose, hK.eq]

theorem liftB_mul {α α' α'' : Type*} [Fintype α']
    (K : Matrix (α'' × (Fin (N' + 1) → Fin d)) (α' × (Fin (N' + 1) → Fin d)) ℂ)
    (L : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    liftB (K * L) = liftB K * liftB L := by
  rw [liftB, liftB, liftB, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem liftB_one {α : Type*} [DecidableEq α] :
    liftB (1 : Matrix (α × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) = 1 := by
  rw [liftB, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem liftB_add {α α' : Type*}
    (K L : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    liftB (K + L) = liftB K + liftB L := by
  ext ⟨a', ⟨x', o'⟩⟩ ⟨a, ⟨x, o⟩⟩; simp only [liftB_apply, Matrix.add_apply]; split_ifs <;> simp

theorem liftB_kronecker_one {α α' : Type*} (K : Matrix α' α ℂ) :
    liftB (K ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) =
      K ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ) := by
  ext ⟨a', ⟨x', o'⟩⟩ ⟨a, ⟨x, o⟩⟩
  simp only [liftB_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x' = x <;> by_cases ho : o' = o <;> simp [hx, ho]

theorem liftB_midLift (E : Type*) [DecidableEq E] {α α' : Type*}
    (K : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    liftB (midLift E K) = midLift E (liftB K) := by
  ext ⟨⟨a', e'⟩, ⟨x', o'⟩⟩ ⟨⟨a, e⟩, ⟨x, o⟩⟩
  simp only [liftB_apply, midLift_apply]
  by_cases ho : o' = o <;> by_cases he : e' = e <;> simp [ho, he]

theorem norm_liftB_le {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (K : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    ‖liftB K‖ ≤ ‖K‖ := by
  rw [liftB, TC.norm_reindex]; exact TC.norm_kronecker_one_le K

theorem cfc_liftB {α : Type*} [Fintype α] [DecidableEq α] (g : ℝ → ℝ)
    (K : Matrix (α × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    cfc g (liftB K) = liftB (cfc g K) := by
  rw [liftB, liftB, TC.cfc_reindex, TC.cfc_kronecker_one]

end LiftB

/-! ### The prepared `B` program state `bPrep` and projection `bProj` -/

/-- Rank-one projection `|prog_N⟩⟨prog_N|` onto the prepared `B` program on `ℬ = ℐ_B × 𝒪_B`. -/
def bProj (d N' : ℕ) [NeZero d] : Matrix (BReg d N') (BReg d N') ℂ :=
  Matrix.of fun p q => (middleData d N').rt p.1 p.2 * star ((middleData d N').rt q.1 q.2)

/-- Preparation isometry `1_α ⊗ |prog_N⟩ : α → α × ℬ` (for `α = Fin d`, `progHat` via `bAssoc`). -/
def bPrep (α : Type*) [DecidableEq α] (d N' : ℕ) [NeZero d] : Matrix (α × BReg d N') α ℂ :=
  Matrix.of fun p a => if p.1 = a then (middleData d N').rt p.2.1 p.2.2 else 0

section BState

variable {d N' : ℕ} [NeZero d]

@[simp] theorem bProj_apply (p q : BReg d N') :
    bProj d N' p q = (middleData d N').rt p.1 p.2 * star ((middleData d N').rt q.1 q.2) :=
  rfl

theorem bProj_isHermitian : (bProj d N').IsHermitian := by
  ext p q; simp only [Matrix.conjTranspose_apply, bProj_apply, star_mul', star_star, mul_comm]

@[simp] theorem bPrep_apply (α : Type*) [DecidableEq α] (a' : α) (p : BReg d N') (a : α) :
    bPrep α d N' (a', p) a = if a' = a then (middleData d N').rt p.1 p.2 else 0 :=
  rfl

theorem bPrep_fin_eq_progHat :
    bPrep (Fin d) d N' =
      Matrix.reindex (bAssoc (Fin d) d N') (Equiv.refl (Fin d)) (middleData d N').progHat := by
  ext ⟨t', ⟨x, o⟩⟩ t; rfl

/-- `bPrep α d N'` is an isometry (`Bsᴴ Bs = 1`, `Boᴴ Bo = 1`).
Proof sketch: entry `(a', a)` collapses the sum over `α` to `a' = a`, leaving
`∑ x o, star (rt x o) * rt x o = (rt * rt).trace = 1` (`rt_herm`, `tr`). -/
theorem bPrep_isometry (α : Type*) [Fintype α] [DecidableEq α] :
    (bPrep α d N')ᴴ * bPrep α d N' = 1 := by
  ext a' a
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a']
  · simp only [Matrix.conjTranspose_apply, bPrep_apply, if_true, Matrix.one_apply]
    by_cases h : a' = a
    · simp only [h, if_true]
      rw [Fintype.sum_prod_type]
      calc ∑ x : Fin (N' + 1) → Fin d, ∑ o : Fin (N' + 1) → Fin d,
              star ((middleData d N').rt x o) * (middleData d N').rt x o
          = ∑ x, ∑ o, (middleData d N').rt x o * (middleData d N').rt o x :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => by
              rw [mul_comm, (middleData d N').rt_herm.apply o x]
        _ = ((middleData d N').rt * (middleData d N').rt).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ = 1 := (middleData d N').tr
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro b hb
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [Matrix.conjTranspose_apply, bPrep_apply, if_neg hb, star_zero, zero_mul]

/-- `bPrep * bPrepᴴ = 1_α ⊗ bProj` (`Pis = Bs Bsᴴ`, `Pio = Bo Boᴴ`).
Proof sketch: entry `((a', p'), (a, p))` collapses the sum over `c : α` to `a' = c`, leaving
`if a' = a then rt p'.1 p'.2 * star (rt p.1 p.2) else 0`. -/
theorem bPrep_mul_conjTranspose (α : Type*) [Fintype α] [DecidableEq α] :
    bPrep α d N' * (bPrep α d N')ᴴ = (1 : Matrix α α ℂ) ⊗ₖ bProj d N' := by
  ext ⟨a', p'⟩ ⟨a, p⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single a']
  · simp only [Matrix.conjTranspose_apply, bPrep_apply, if_true, Matrix.kronecker_apply,
      Matrix.one_apply, bProj_apply]
    by_cases h : a' = a
    · simp only [h, if_true, one_mul]
    · simp only [h, Ne.symm h, if_false, star_zero, mul_zero, zero_mul]
  · intro c hc
    simp only [Matrix.conjTranspose_apply, bPrep_apply, if_neg (Ne.symm hc), zero_mul]

/-- `bProj` is idempotent (`bPrep_isometry` and `bPrep_mul_conjTranspose` at `α = Unit`). -/
theorem bProj_mul_self : bProj d N' * bProj d N' = bProj d N' := by
  have h : ((1 : Matrix Unit Unit ℂ) ⊗ₖ bProj d N') * ((1 : Matrix Unit Unit ℂ) ⊗ₖ bProj d N') =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ bProj d N' := by
    rw [← bPrep_mul_conjTranspose Unit, Matrix.mul_assoc, ← Matrix.mul_assoc (bPrep Unit d N')ᴴ,
      bPrep_isometry Unit, Matrix.one_mul]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
  ext p q
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using
    congrFun (congrFun h ((), p)) ((), q)

/-- Operators on `α` intertwine `bPrep`: `bPrep β * K = (K ⊗ 1_ℬ) * bPrep α` (in particular
`Bo * stine A = V * Bs` for `UBDeltaBound.TwoProg.norm_M_sub_V_le`).
Proof sketch: entry `((b, p), a)` of both sides equals `K b a * rt p.1 p.2`. -/
theorem bPrep_mul_left {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (K : Matrix β α ℂ) :
    bPrep β d N' * K = (K ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)) * bPrep α d N' := by
  ext ⟨b, p⟩ a
  rw [Matrix.mul_apply, Fintype.sum_eq_single b]
  · simp only [bPrep_apply, if_true]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · rw [Fintype.sum_eq_single p]
      · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, bPrep_apply, if_true]
        ring
      · intro p' hp'
        simp only [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hp'), mul_zero, zero_mul]
    · intro b' hb'
      exact Finset.sum_eq_zero fun p' _ => by simp only [bPrep_apply, if_neg hb', mul_zero]
  · intro b' hb'
    simp only [bPrep_apply, if_neg (Ne.symm hb'), zero_mul]

/-- Compressing `liftB Y` with `bPrep` gives the partial expectation `E_B Y` (UB D7, A0).
Proof sketch: entry `(a', a)` collapses the sums over `α'`, `α` and `o₁ = o₂ = o`, leaving
`∑ x₁ x₂, (∑ o, rt x₂ o * star (rt x₁ o)) * Y (a', x₁) (a, x₂) = E_B Y a' a`
(`PortData.sigma_eq_mul_conjTranspose`, `PortData.expect_apply`). -/
theorem bPrep_expect {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (Y : Matrix (α' × (Fin (N' + 1) → Fin d)) (α × (Fin (N' + 1) → Fin d)) ℂ) :
    (bPrep α' d N')ᴴ * liftB Y * bPrep α d N' = (middleData d N').expect Y := by
  ext a' a
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a']
  · rw [PortData.expect_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, bPrep_apply, if_true]
    calc ∑ o₁ : Fin (N' + 1) → Fin d, star ((middleData d N').rt x₁ o₁) *
            ∑ b : α × BReg d N', liftB Y (a', (x₁, o₁)) b * bPrep α d N' b a
        = ∑ o₁, star ((middleData d N').rt x₁ o₁) *
            ∑ x₂ : Fin (N' + 1) → Fin d, Y (a', x₁) (a, x₂) * (middleData d N').rt x₂ o₁ := by
          refine Finset.sum_congr rfl fun o₁ _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_eq_single a]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Fintype.sum_eq_single o₁]
            · simp only [liftB_apply, if_true, bPrep_apply]
            · intro o₂ ho₂
              simp only [liftB_apply, if_neg (Ne.symm ho₂), zero_mul]
          · intro b hb
            exact Finset.sum_eq_zero fun p _ => by simp only [bPrep_apply, if_neg hb, mul_zero]
      _ = ∑ o₁, ∑ x₂, (middleData d N').rt x₂ o₁ * star ((middleData d N').rt x₁ o₁) *
            Y (a', x₁) (a, x₂) := by
          refine Finset.sum_congr rfl fun o₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x₂ _ => by ring
      _ = ∑ x₂, (∑ o₁, (middleData d N').rt x₂ o₁ * star ((middleData d N').rt x₁ o₁)) *
            Y (a', x₁) (a, x₂) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x₂ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x₂, (middleData d N').sigma x₂ x₁ * Y (a', x₁) (a, x₂) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [(middleData d N').sigma_eq_mul_conjTranspose, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply]
  · intro b hb
    exact Finset.sum_eq_zero fun p _ => by
      simp only [Matrix.conjTranspose_apply, bPrep_apply, if_neg hb, star_zero, zero_mul]

end BState

/-! ### Interaction with `crossX` and `Dop` -/

section CrossLift

variable {d : ℕ} [NeZero d]

/-- `crossXacc` commutes with `liftB`: `U_A† (F ⊗ 1_{𝒪_B}) U_A = (U_A† F U_A) ⊗ 1_{𝒪_B}`.
Proof sketch: expand `crossXacc` entrywise at `((q', (x', o')), (q, (x, o)))`; the factor
`if o' = o` in `liftB F` pulls out of the sums over `Fin d × ZC d m'`. -/
theorem crossXacc_liftB (m' N' : ℕ)
    (F : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) :
    crossXacc m' (liftB F) = liftB (crossXacc m' F) := by
  rw [crossXacc, crossXacc, ← liftB_kronecker_one, ← liftB_midLift, liftB_conjTranspose,
    ← liftB_mul, ← liftB_mul]

theorem crossX_liftB (m' N' : ℕ) (I : Type*) [Fintype I] [DecidableEq I]
    (F : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) :
    crossX m' I (liftB F) = liftB (crossX m' I F) := by
  rw [crossX_eq_midLift, crossX_eq_midLift, crossXacc_liftB, liftB_midLift]

/-- Functions of `crossX m' I F` act as the identity on the `A` environments (matches
`cfc TC.pf (crossXacc m' (Dop d N'))` and `cfc TC.ff ...` in `UBRouteZero`). -/
theorem cfc_crossX_eq_midLift (m' : ℕ) (I : Type*) [Fintype I] [DecidableEq I]
    {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] (g : ℝ → ℝ)
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    cfc g (crossX m' I F) = midLift (Fin (m' + 1) → I) (cfc g (crossXacc m' F)) := by
  rw [crossX_eq_midLift, UBTwoProgInstAux.cfc_midLift]

/-- **F2 (`‖D Π‖ ≤ 2.8868 a_B`)** on `Fin d × ℬ`.
Proof sketch: rewrite `1 ⊗ bProj = bPrep * bPrepᴴ` (`bPrep_mul_conjTranspose`) and
`bPrep_fin_eq_progHat` to recognize a `bAssoc`-reindexing of
`(Dop d N' ⊗ₖ 1) * (progHat * progHatᴴ)`; apply `TC.norm_reindex` and
`UBCentered.norm_Dop_mul_progHat_proj_le`. -/
theorem norm_liftB_Dop_mul_bProj_le (N' : ℕ) :
    ‖liftB (Dop d N') * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N')‖ ≤ 2.8868 * aB d N' := by
  rw [← bPrep_mul_conjTranspose (Fin d) (d := d) (N' := N'), bPrep_fin_eq_progHat]
  have heq : liftB (Dop d N') *
        (Matrix.reindex (bAssoc (Fin d) d N') (Equiv.refl (Fin d)) (middleData d N').progHat *
          (Matrix.reindex (bAssoc (Fin d) d N') (Equiv.refl (Fin d)) (middleData d N').progHat)ᴴ) =
      Matrix.reindex (bAssoc (Fin d) d N') (bAssoc (Fin d) d N')
        ((Dop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
          ((middleData d N').progHat * (middleData d N').progHatᴴ)) := by
    rw [liftB, Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [heq, TC.norm_reindex]
  exact norm_Dop_mul_progHat_proj_le

/-- `Π D Π = 0` on `Fin d × ℬ` (`E_B D = 0`, `UBCentered.expect_Dop`). -/
theorem bProj_mul_liftB_Dop_mul_bProj (N' : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N') * liftB (Dop d N') *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N') = 0 := by
  rw [← bPrep_mul_conjTranspose (Fin d) (d := d) (N' := N')]
  calc bPrep (Fin d) d N' * (bPrep (Fin d) d N')ᴴ * liftB (Dop d N') *
        (bPrep (Fin d) d N' * (bPrep (Fin d) d N')ᴴ)
      = bPrep (Fin d) d N' * ((bPrep (Fin d) d N')ᴴ * liftB (Dop d N') * bPrep (Fin d) d N') *
          (bPrep (Fin d) d N')ᴴ := by simp only [Matrix.mul_assoc]
    _ = bPrep (Fin d) d N' * (middleData d N').expect (Dop d N') * (bPrep (Fin d) d N')ᴴ := by
        rw [bPrep_expect]
    _ = 0 := by rw [expect_Dop, Matrix.mul_zero, Matrix.zero_mul]

end CrossLift

/-! ### The `TwoProg` instance (`twoProgOf`, UB module 22) -/

/-- **UB module 22, `twoProgOf`**: concrete `TwoProg` instance on `𝒮 = Fin d × ℬ`,
`𝒦 = AReg d m' I × ℬ`, `𝒪 = (Fin d × I) × ℬ` (`ℬ = BReg d N'`), combining Lemma 11 (`UBCrossing`)
and the centring estimates (`UBCentered`). -/
def twoProgOf (d m' N' : ℕ) [NeZero d] (hm : d ^ 2 ≤ m' + 1) {I : Type*} [Fintype I]
    [DecidableEq I] (A : I → Matrix (Fin d) (Fin d) ℂ) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    TwoProg (Fin d × BReg d N') (AReg d m' I × BReg d N') ((Fin d × I) × BReg d N') where
  T := crossT m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)
  J := crossJ m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)
  W := crossW m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)
  V := stine A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)
  X := crossX m' I (liftB (Dop d N'))
  Pik := (1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ bProj d N'
  Pis := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N'
  Pio := (1 : Matrix (Fin d × I) (Fin d × I) ℂ) ⊗ₖ bProj d N'
  γ := bellGamma d m'
  s := Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1))
  b := aB d N'
  κ := 2.8868
  hT := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      crossT_isometry m' hA, Matrix.mul_one, Matrix.one_kronecker_one]
  hJ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      crossJ_isometry m' hA, Matrix.mul_one, Matrix.one_kronecker_one]
  hJT := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      lemma11_i m' hA, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  hγ := ⟨bellGamma_nonneg, bellGamma_le_one⟩
  hWJ := by rw [← Matrix.mul_kronecker_mul, crossW_mul_crossJ m' hA, Matrix.mul_one]
  hW := (TC.norm_kronecker_one_le _).trans (norm_crossW_le m' hA)
  hQT := by
    rw [crossJ_kronecker_mul_conjTranspose, UBTwoProgInstAux.one_sub_kronecker_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact (TC.norm_kronecker_one_le _).trans (norm_Q_crossT_le m' hA)
  hWQ := by
    rw [crossJ_kronecker_mul_conjTranspose, UBTwoProgInstAux.one_sub_kronecker_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact (TC.norm_kronecker_one_le _).trans (lemma11_iii m' hA)
  hs := ⟨Real.sqrt_nonneg _,
    Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by exact_mod_cast hm))⟩
  hXh := crossX_isHermitian m' I (liftB_isHermitian Dop_isHermitian)
  hXn := (norm_crossX_le m' I _).trans ((norm_liftB_le _).trans norm_Dop_le)
  hXc := by
    rw [crossJ_kronecker_mul_conjTranspose]
    have h1 := norm_lie_crossX_le m' hA (liftB (Dop d N'))
    have hD : ‖liftB (Dop d N')‖ ≤ 1 / 4 := (norm_liftB_le _).trans norm_Dop_le
    have hs : 0 ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := Real.sqrt_nonneg _
    nlinarith
  hPiXPi := by
    rw [one_kronecker_mul_crossX, crossX_mul_one_kronecker, bProj_mul_liftB_Dop_mul_bProj,
      crossX_zero]
  hXPin := by
    rw [crossX_mul_one_kronecker]
    exact (norm_crossX_le m' I _).trans (norm_liftB_Dop_mul_bProj_le N')
  hXPic := by
    rw [crossJ_kronecker_mul_conjTranspose, crossX_mul_one_kronecker]
    have h1 := norm_lie_crossX_le m' hA
      (liftB (Dop d N') * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N'))
    have h2 := norm_liftB_Dop_mul_bProj_le (d := d) N'
    have hs : 0 ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := Real.sqrt_nonneg _
    nlinarith
  hb := aB_pos d N'
  hκ := ⟨by norm_num, le_rfl⟩
  hPik := by
    show ((1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ bProj d N')ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, bProj_isHermitian.eq]
  hPik2 := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, bProj_mul_self]
  hPis := by
    show ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ bProj d N')ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, bProj_isHermitian.eq]
  hTPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  hJPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  hWPi := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]

section TwoProgDerived

variable {d : ℕ} [NeZero d] (m' N' : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
  (A : I → Matrix (Fin d) (Fin d) ℂ)

theorem twoProgOf_s_sq (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (twoProgOf d m' N' hm A hA).s ^ 2 = (d : ℝ) ^ 2 / ((m' : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

theorem twoProgOf_S (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (twoProgOf d m' N' hm A hA).S = crossS m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ) := by
  show (crossJ m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)) *
      (crossT m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, crossS]

theorem twoProgOf_pX (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (twoProgOf d m' N' hm A hA).pX = liftB (cfc TC.pf (crossX m' I (Dop d N'))) := by
  show cfc TC.pf (crossX m' I (liftB (Dop d N'))) = _; rw [crossX_liftB, cfc_liftB]

theorem twoProgOf_fX (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (twoProgOf d m' N' hm A hA).fX = liftB (cfc TC.ff (crossX m' I (Dop d N'))) := by
  show cfc TC.ff (crossX m' I (liftB (Dop d N'))) = _; rw [crossX_liftB, cfc_liftB]

/-- **Master plan row `UBTwoProgInst`, E12a**: `‖Δ Π‖ ≤ 31.1 a_A a_B`. -/
theorem twoProgOf_norm_delta_Pi (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖(twoProgOf d m' N' hm A hA).delta * (twoProgOf d m' N' hm A hA).Pis‖ ≤
      31.1 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) := by
  have h := (twoProgOf d m' N' hm A hA).norm_delta_Pi; rwa [twoProgOf_s_sq] at h

/-- **Master plan row `UBTwoProgInst`, E12b**: `‖Π Δ Π‖ ≤ 125.6 a_A a_B²`. -/
theorem twoProgOf_norm_Pi_delta_Pi (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖(twoProgOf d m' N' hm A hA).Pio * (twoProgOf d m' N' hm A hA).delta *
        (twoProgOf d m' N' hm A hA).Pis‖ ≤
      125.6 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
  have h := (twoProgOf d m' N' hm A hA).norm_Pi_delta_Pi; rwa [twoProgOf_s_sq] at h

end TwoProgDerived

/-! ### The lifted truncation remainder `ZopLift` and its bounds (E13) -/

/-- `Z = p(L) p(D) − 1` placed on `𝒪 = (Fin d × I) × ℬ` (identity on `I` and `𝒪_B`). -/
def ZopLift (d N' : ℕ) [NeZero d] (I : Type*) [DecidableEq I] :
    Matrix ((Fin d × I) × BReg d N') ((Fin d × I) × BReg d N') ℂ :=
  midLift I (liftB (Zop d N'))

section ZopBounds

variable {d : ℕ} [NeZero d] (N' : ℕ) (I : Type*) [DecidableEq I]

theorem ZopLift_isHermitian : (ZopLift d N' I).IsHermitian := by
  show (midLift I (liftB (Zop d N')))ᴴ = midLift I (liftB (Zop d N'))
  rw [UBCrossingAux.midLift_conjTranspose, liftB_conjTranspose, Zop_isHermitian.eq]

variable [Fintype I]

/-- Compressing `ZopLift` with `Bo` gives `(E_B Z) ⊗ 1_I`.
Proof sketch: `ZopLift d N' I = liftB (midLift I (Zop d N'))` (`liftB_midLift`), so `bPrep_expect`
gives `(middleData d N').expect (midLift I (Zop d N'))`, which equals `(E_B Z) ⊗ₖ 1_I` entrywise. -/
theorem bPrep_expect_ZopLift :
    (bPrep (Fin d × I) d N')ᴴ * ZopLift d N' I * bPrep (Fin d × I) d N' =
      (middleData d N').expect (Zop d N') ⊗ₖ (1 : Matrix I I ℂ) := by
  rw [ZopLift, ← liftB_midLift, bPrep_expect]
  ext ⟨t', i'⟩ ⟨t, i⟩
  rw [PortData.expect_apply, Matrix.kronecker_apply, PortData.expect_apply, Matrix.one_apply]
  by_cases hi : i' = i
  · simp only [hi, if_true, mul_one, midLift_apply]
  · simp only [hi, if_false, mul_zero, midLift_apply, Finset.sum_const_zero]

/-- **E13 (`‖E_B Z‖ ≤ 1778 a_B³`)** on `𝒪 = (Fin d × I) × ℬ`. -/
theorem norm_expect_ZopLift_le :
    ‖(bPrep (Fin d × I) d N')ᴴ * ZopLift d N' I * bPrep (Fin d × I) d N'‖ ≤
      1778 * aB d N' ^ 3 := by
  rw [bPrep_expect_ZopLift]; exact (TC.norm_kronecker_one_le _).trans norm_expect_Zop_le

/-- **E13 (`‖Z T_B‖ ≤ 60 a_B`)** on `𝒪 = (Fin d × I) × ℬ`.
Proof sketch: show entrywise that `ZopLift d N' I * bPrep (Fin d × I) d N'` is the
`UBTwoProgInstAux.zopRowEquiv`-reindexing of
`((Zop d N' ⊗ₖ 1_{𝒪_B}) * (middleData d N').progHat) ⊗ₖ (1 : Matrix I I ℂ)`, then apply
`TC.norm_reindex`, `TC.norm_kronecker_one_le` and `UBCentered.norm_Zop_mul_progHat_le`. -/
theorem norm_ZopLift_mul_bPrep_le :
    ‖ZopLift d N' I * bPrep (Fin d × I) d N'‖ ≤ 60 * aB d N' := by
  have heq : ZopLift d N' I * bPrep (Fin d × I) d N' =
      Matrix.reindex (UBTwoProgInstAux.zopRowEquiv d N' I) (Equiv.refl (Fin d × I))
        (((Zop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
          (middleData d N').progHat) ⊗ₖ (1 : Matrix I I ℂ)) := by
    ext ⟨⟨t', i'⟩, ⟨x', o'⟩⟩ ⟨t, i⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (t, i)]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      show ∑ p : BReg d N', ZopLift d N' I ((t', i'), (x', o')) ((t, i), p) *
            bPrep (Fin d × I) d N' ((t, i), p) (t, i) =
          ((Zop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
            (middleData d N').progHat) ((t', x'), o') t * (1 : Matrix I I ℂ) i' i
      simp only [ZopLift, midLift_apply, bPrep_apply, if_true, Matrix.one_apply]
      by_cases hi : i' = i
      · simp only [hi, if_true, mul_one]
        rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
        calc ∑ x : Fin (N' + 1) → Fin d, ∑ o : Fin (N' + 1) → Fin d,
              liftB (Zop d N') (t', (x', o')) (t, (x, o)) * (middleData d N').rt x o
            = ∑ x : Fin (N' + 1) → Fin d, Zop d N' (t', x') (t, x) * (middleData d N').rt x o' := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_eq_single o']
              · simp only [liftB_apply, if_true]
              · intro o ho
                simp only [liftB_apply, if_neg (Ne.symm ho), zero_mul]
          _ = ∑ a : Fin d × (Fin (N' + 1) → Fin d), ∑ o : Fin (N' + 1) → Fin d,
                (Zop d N' ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ))
                  ((t', x'), o') (a, o) * (middleData d N').progHat (a, o) t := by
              rw [Fintype.sum_prod_type, Fintype.sum_eq_single t]
              · refine Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_eq_single o']
                · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one,
                    PortData.progHat_apply, if_true]
                · intro o ho
                  simp only [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm ho), mul_zero,
                    zero_mul]
              · intro t₁ ht₁
                refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun o _ => ?_
                simp only [PortData.progHat_apply, if_neg ht₁, mul_zero]
      · simp only [hi, if_false, zero_mul, mul_zero, Finset.sum_const_zero]
    · intro b hb
      exact Finset.sum_eq_zero fun p _ => by simp only [bPrep_apply, if_neg hb, mul_zero]
  rw [heq, TC.norm_reindex]
  exact (TC.norm_kronecker_one_le _).trans norm_Zop_mul_progHat_le

end ZopBounds

/-! ### The projected route-0 operator `Mop` and `‖M − V‖ ≤ 3770 a_A a_B²` (E14) -/

/-- **UB D15, module 22 `Mop`** (`eq:upper-M`):
`M = E_B[(1 + Z) W f(X) S p(X) T] : 𝒯 → 𝒯 ⊗ ℰ_A`. -/
def Mop (d m' N' : ℕ) [NeZero d] {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × I) (Fin d) ℂ :=
  (middleData d N').expect (
    midLift I (1 + Zop d N') *
      (crossW m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
      cfc TC.ff (crossX m' I (Dop d N')) *
      (crossS m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
      cfc TC.pf (crossX m' I (Dop d N')) *
      (crossT m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)))

section MopBounds

variable {d : ℕ} [NeZero d] (m' N' : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
  (A : I → Matrix (Fin d) (Fin d) ℂ)

/-- **Appendix G.3 form of `Mop`** (for `UBRouteZeroLift` / `UBRouteZero`):
`M = E_B[√G_B p(D) (W f(X₂) J)(T† p(X₁) T)]`, with `1 + Z = √G_B p(D)` (`UBCentered.one_add_Zop`)
and accessible `crossXacc` lifted on the `A` environments (`cfc_crossX_eq_midLift`). -/
theorem Mop_eq_sqrtGram_split :
    Mop d m' N' A =
      (middleData d N').expect (
        midLift I ((middleData d N').sqrtGram * cfc TC.pf (Dop d N')) *
          ((crossW m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
            midLift (Fin (m' + 1) → I) (cfc TC.ff (crossXacc m' (Dop d N'))) *
            (crossJ m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ))) *
          ((crossT m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ))ᴴ *
            midLift (Fin (m' + 1) → I) (cfc TC.pf (crossXacc m' (Dop d N'))) *
            (crossT m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)))) := by
  have hS : crossS m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ) =
      (crossJ m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)) *
        (crossT m' A ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, crossS]
  rw [Mop, one_add_Zop, cfc_crossX_eq_midLift, cfc_crossX_eq_midLift, hS]
  congr 1; simp only [Matrix.mul_assoc]

/-- **`Mop` as the `TwoProg` expression of `UBDeltaBound`**.
Proof sketch: rewrite `1 + ZopLift = liftB (midLift I (1 + Zop d N'))`, `D.W`, `D.S`, `D.T` via
`liftB_kronecker_one` (`twoProgOf_S`), `D.fX`/`D.pX` via `twoProgOf_fX`/`twoProgOf_pX`; combine
with `liftB_mul` and conclude with `bPrep_expect`. -/
theorem Mop_eq_twoProg (hm : d ^ 2 ≤ m' + 1) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    Mop d m' N' A =
      let D := twoProgOf d m' N' hm A hA
      (bPrep (Fin d × I) d N')ᴴ * (1 + ZopLift d N' I) *
        (D.W * D.fX * D.S * D.pX * D.T) * bPrep (Fin d) d N' := by
  have hZ : (1 : Matrix ((Fin d × I) × BReg d N') ((Fin d × I) × BReg d N') ℂ) + ZopLift d N' I =
      liftB (midLift I (1 + Zop d N')) := by
    rw [UBCrossingAux.midLift_add, UBCrossingAux.midLift_one, liftB_add, liftB_one, liftB_midLift,
      ZopLift]
  dsimp only
  rw [Mop, ← bPrep_expect, hZ, twoProgOf_fX, twoProgOf_S, twoProgOf_pX]
  change (bPrep (Fin d × I) d N')ᴴ * liftB _ * bPrep (Fin d) d N' =
    (bPrep (Fin d × I) d N')ᴴ * liftB _ *
      ((crossW m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)) * liftB _ *
        (crossS m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ)) * liftB _ *
        (crossT m' A ⊗ₖ (1 : Matrix (BReg d N') (BReg d N') ℂ))) * bPrep (Fin d) d N'
  rw [← liftB_kronecker_one (crossW m' A), ← liftB_kronecker_one (crossS m' A),
    ← liftB_kronecker_one (crossT m' A)]
  simp only [Matrix.mul_assoc, ← liftB_mul]

/-- **UB module 22, `Mop_sub_stine`** (Section 4.3, E14; Table 1.4):
`δ = ‖M − V_A‖ ≤ 3770 · a_A · a_B²` for `d² ≤ m' + 1 ≤ N' + 1`.
Proof sketch: rewrite `Mop` with `Mop_eq_twoProg`, apply `TwoProg.norm_M_sub_V_le` to
`D = twoProgOf d m' N' hm A hA` with `Bs = bPrep (Fin d) d N'`, `Bo = bPrep (Fin d × I) d N'`,
`V₀ = stine A` and `Z = ZopLift d N' I`, and rewrite `D.s ^ 2` with `twoProgOf_s_sq`. -/
theorem Mop_sub_stine (hm : d ^ 2 ≤ m' + 1) (hmN : m' ≤ N') (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖Mop d m' N' A - stine A‖ ≤
      3770 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
  rw [Mop_eq_twoProg m' N' A hm hA]
  dsimp only
  let D := twoProgOf d m' N' hm A hA
  have hbs : D.b ≤ D.s ^ 2 := by
    rw [twoProgOf_s_sq]
    change aB d N' ≤ (d : ℝ) ^ 2 / ((m' : ℝ) + 1)
    rw [aB_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmN)
  have h := D.norm_M_sub_V_le (bPrep (Fin d) d N') (bPrep (Fin d × I) d N') (stine A)
    (ZopLift d N' I) (bPrep_isometry (Fin d)) (bPrep_isometry (Fin d × I))
    (bPrep_mul_conjTranspose (Fin d)).symm (bPrep_mul_conjTranspose (Fin d × I)).symm
    (bPrep_mul_left (stine A)) (ZopLift_isHermitian N' I)
    (norm_expect_ZopLift_le N' I) (norm_ZopLift_mul_bPrep_le N' I) hbs
  simpa only [D, twoProgOf_s_sq, aB_def] using h

/-- Gram form of `Mop_sub_stine` (for `UBThreeBatchTheorem.gram_defect`):
`(M − V_A)† (M − V_A) ⪯ (3770 a_A a_B²)² · 1`. -/
theorem Mop_sub_stine_gram (hm : d ^ 2 ≤ m' + 1) (hmN : m' ≤ N') (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (Mop d m' N' A - stine A)ᴴ * (Mop d m' N' A - stine A) ≤
      (((3770 * ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) *
          ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine (TC.conjTranspose_mul_self_le _).trans ?_
  exact UBCenteredAux.ofReal_smul_one_le
    (pow_le_pow_left₀ (norm_nonneg _) (Mop_sub_stine m' N' A hm hmN hA) 2)

end MopBounds

end

end Indefinite.UB
