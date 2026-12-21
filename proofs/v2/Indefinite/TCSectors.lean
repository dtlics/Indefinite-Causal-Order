import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier C shared layer: sectors of the target space (`TCSectors`)

**Paper.** Section 3 (`sec:paths`, `sec:causal`): the data register has `n = 2^k` levels; the
boxes move it from path `0` ("at the start / returned") to path `1` ("between the boxes") and
back, may flip a qubit `h`, and may stop the trip early on a third path `⊥`, "for a total
dimension of `6n`".  Appendix B (`app:variation`, `eq:family`, `sec:completion`): inputs on `⊥`
(and on the unused levels) get a fixed action, and for large `d` one takes a power of two
`n = Θ(d)`.  Appendix F (`app:separate`): "choose a power of two `n = Θ(d)` as in
Appendix B".

**Plan.** Tier C outline 3.3 (`TC.Sectors k D`), 5.1 (row `TCSectors`), resolutions
R13 (LC's `Sectors` and LApp's `Levels` merged here) and R23 (`chooseK` serves Theorem 2, through
`chooseK (d / 2)`, and Theorem 6, through `chooseK d`).  Source sections: lower-bound outline
D1 and 5.2 `LCBell` (`Path`, `Sectors`, `Sectors.std`, `Π_x`, `P_unused`) and
lower-bound appendix outline 5.2 `LAppLevels` (`chooseK`, `chooseK_spec`, `levels`, `pathProj`,
`Zh`, `Xh`, `unusedProj`) and [S3].

## Contents

* `Dat k = Fin k → Fin 2` (the data register, `n = 2^k` levels; this is the master plan's
  convention, LC's pseudocode wrote `Fin (2^k)`), `Path = {zero, one, bot}` and the core levels
  `Core k = Path × Fin 2 × Dat k` (`6·2^k` of them: path, qubit `h`, data).
* `Sectors k D`: an equivalence `e : Fin D ≃ Core k ⊕ Fin (D - 6·2^k)`, the second summand being
  the unused levels.  `Sectors.std` builds one when `6·2^k ≤ D`; conversely `six_mul_le` shows
  that a sector decomposition forces `6·2^k ≤ D`.
* `chooseK d = Nat.log 2 (d / 6)`: for `d ≥ 6`, `n = 2^k` is the largest power of two with
  `6n ≤ d` (`le_chooseK`), so `6n ≤ d < 12n` (`chooseK_spec`), `d² < 144 n²` and `n₀ < n`
  whenever `12 n₀ ≤ d` ([S3]).
* Levels and coordinates: `lvl x h u`, `unusedLvl j`, `path`, `qubit`, `data`, `setData` (with
  the lens laws, used by `TCRegisters` for the output data register), and `sum_eq`.
* Operators on `Fin D`: `blockOp X Y` (block `X` on the core, `Y` on the unused levels),
  `coreOp P Q A = P ⊗ Q ⊗ A` on (path, `h`, data) and `0` on the unused levels, and `qubitOp Q`,
  `dataOp A` (the identity on the other factors and on the unused levels).
* Projections: `pathProj x` (`Π_x`) and `unusedProj` (`P_unused`), with
  `Σ_x Π_x + P_unused = 1`; the Paulis `Zh`, `Xh` on the qubit `h` (the identity on the unused
  levels, so that both are Hermitian involutions of `ℂ^D`).
-/

open scoped Kronecker
open Matrix

namespace Indefinite.TC

noncomputable section

/-! ### Data, paths and core levels -/

/-- The data register: `k` bits, that is `n = 2 ^ k` levels. -/
abbrev Dat (k : ℕ) := Fin k → Fin 2

theorem card_dat (k : ℕ) : Fintype.card (Dat k) = 2 ^ k :=
  (Fintype.card_congr finFunctionFinEquiv).trans (Fintype.card_fin _)

/-- The path register: `zero` (at the start, or returned), `one` (between the two boxes) and
`bot` (`⊥`: the trip was stopped early). -/
inductive Path
  | zero
  | one
  | bot
  deriving DecidableEq, Fintype, Inhabited

/-- `Path ≃ Fin 3`, with `zero ↦ 0`, `one ↦ 1`, `bot ↦ 2`. -/
def Path.equivFin : Path ≃ Fin 3 where
  toFun x := match x with
    | .zero => 0
    | .one => 1
    | .bot => 2
  invFun := ![Path.zero, Path.one, Path.bot]
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem card_path : Fintype.card Path = 3 :=
  (Fintype.card_congr Path.equivFin).trans (Fintype.card_fin 3)

/-- Sums over the three paths. -/
theorem Path.sum_univ {M : Type*} [AddCommMonoid M] (f : Path → M) :
    ∑ x, f x = f .zero + f .one + f .bot := by
  rw [← Path.equivFin.symm.sum_comp f, Fin.sum_univ_three]
  rfl

/-- The core levels: path, qubit `h` and data (`6 · 2 ^ k` levels). -/
abbrev Core (k : ℕ) := Path × Fin 2 × Dat k

/-- `Core k ≃ Fin (6 * 2 ^ k)`. -/
def coreEquivFin (k : ℕ) : Core k ≃ Fin (6 * 2 ^ k) :=
  ((Path.equivFin.prodCongr ((Equiv.refl (Fin 2)).prodCongr finFunctionFinEquiv)).trans
      ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv)).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

theorem card_core (k : ℕ) : Fintype.card (Core k) = 6 * 2 ^ k :=
  (Fintype.card_congr (coreEquivFin k)).trans (Fintype.card_fin _)

/-! ### Sector decompositions -/

/-- A sector decomposition of the target space `Fin D`: the core levels `(path, h, data)` and
`D - 6·2^k` unused levels.  On the unused levels (as on path `⊥`) every family box acts by a
fixed operation with an orthogonal environment label. -/
structure Sectors (k D : ℕ) where
  /-- `Fin D ≃ (Path × Fin 2 × Dat k) ⊕ Fin (D - 6·2^k)`. -/
  e : Fin D ≃ Core k ⊕ Fin (D - 6 * 2 ^ k)

/-- The standard sector decomposition of `Fin D`, for `6 · 2 ^ k ≤ D`. -/
def Sectors.std {k D : ℕ} (h : 6 * 2 ^ k ≤ D) : Sectors k D where
  e := (finCongr (show D = 6 * 2 ^ k + (D - 6 * 2 ^ k) by omega)).trans
    (finSumFinEquiv.symm.trans ((coreEquivFin k).symm.sumCongr (Equiv.refl _)))

/-! ### The choice of `k` -/

/-- `chooseK d = log₂ ⌊d / 6⌋`.  For `d ≥ 6`, `n = 2 ^ chooseK d` is the largest power of two
with `6n ≤ d` (Theorem 6 uses `chooseK d`; Theorem 2, after the selector halves `d`, uses
`chooseK (d / 2)`). -/
def chooseK (d : ℕ) : ℕ := Nat.log 2 (d / 6)

theorem lt_twelve_mul_two_pow_chooseK (d : ℕ) : d < 12 * 2 ^ chooseK d := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (d / 6)
  simp only [Nat.succ_eq_add_one, pow_succ] at h
  unfold chooseK
  omega

theorem six_mul_two_pow_chooseK_le {d : ℕ} (hd : 6 ≤ d) : 6 * 2 ^ chooseK d ≤ d := by
  have h := Nat.pow_log_le_self 2 (show d / 6 ≠ 0 by omega)
  unfold chooseK
  omega

/-- [S3]: `n = 2 ^ chooseK d` satisfies `6n ≤ d < 12n`. -/
theorem chooseK_spec {d : ℕ} (hd : 6 ≤ d) :
    6 * 2 ^ chooseK d ≤ d ∧ d < 12 * 2 ^ chooseK d :=
  ⟨six_mul_two_pow_chooseK_le hd, lt_twelve_mul_two_pow_chooseK d⟩

/-- Maximality: `6 · 2 ^ j ≤ d` implies `j ≤ chooseK d`. -/
theorem le_chooseK {d j : ℕ} (h : 6 * 2 ^ j ≤ d) : j ≤ chooseK d :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem one_le_chooseK {d : ℕ} (hd : 12 ≤ d) : 1 ≤ chooseK d :=
  le_chooseK (by norm_num; omega)

theorem chooseK_mono {d d' : ℕ} (h : d ≤ d') : chooseK d ≤ chooseK d' := by
  unfold chooseK
  exact Nat.log_mono_right (by omega)

/-- [S3]: `12 n₀ ≤ d` gives `n₀ < n`. -/
theorem lt_two_pow_chooseK {d n₀ : ℕ} (h : 12 * n₀ ≤ d) : n₀ < 2 ^ chooseK d := by
  have := lt_twelve_mul_two_pow_chooseK d
  omega

/-- [S3]: `d² < 144 n² = 144 N`. -/
theorem sq_lt_chooseK (d : ℕ) : d ^ 2 < 144 * (2 ^ chooseK d) ^ 2 := by
  have h := lt_twelve_mul_two_pow_chooseK d
  calc d ^ 2 < (12 * 2 ^ chooseK d) ^ 2 := by gcongr
    _ = 144 * (2 ^ chooseK d) ^ 2 := by ring

namespace Sectors

variable {k D : ℕ}

/-- A sector decomposition forces `6 · 2 ^ k ≤ D`. -/
theorem six_mul_le (S : Sectors k D) : 6 * 2 ^ k ≤ D := by
  have h := Fintype.card_congr S.e
  rw [Fintype.card_fin, Fintype.card_sum, card_core, Fintype.card_fin] at h
  omega

theorem pos (S : Sectors k D) : 0 < D := by
  have h1 := S.six_mul_le
  have h2 : 0 < 2 ^ k := pow_pos (by norm_num) k
  omega

variable (S : Sectors k D)

/-! #### Levels -/

/-- The core level `|x, h, u⟩` (path `x`, qubit `h`, data `u`). -/
def lvl (x : Path) (h : Fin 2) (u : Dat k) : Fin D := S.e.symm (Sum.inl (x, h, u))

/-- The unused level number `j`. -/
def unusedLvl (j : Fin (D - 6 * 2 ^ k)) : Fin D := S.e.symm (Sum.inr j)

@[simp] theorem e_lvl (x : Path) (h : Fin 2) (u : Dat k) :
    S.e (S.lvl x h u) = Sum.inl (x, h, u) :=
  S.e.apply_symm_apply _

@[simp] theorem e_unusedLvl (j : Fin (D - 6 * 2 ^ k)) : S.e (S.unusedLvl j) = Sum.inr j :=
  S.e.apply_symm_apply _

theorem e_symm_inl (a : Core k) : S.e.symm (Sum.inl a) = S.lvl a.1 a.2.1 a.2.2 := rfl

theorem e_symm_inr (j : Fin (D - 6 * 2 ^ k)) : S.e.symm (Sum.inr j) = S.unusedLvl j := rfl

@[simp] theorem lvl_inj {x x' : Path} {h h' : Fin 2} {u u' : Dat k} :
    S.lvl x h u = S.lvl x' h' u' ↔ x = x' ∧ h = h' ∧ u = u' := by
  simp [lvl]

@[simp] theorem unusedLvl_inj {j j' : Fin (D - 6 * 2 ^ k)} :
    S.unusedLvl j = S.unusedLvl j' ↔ j = j' := by
  simp [unusedLvl]

@[simp] theorem lvl_ne_unusedLvl (x : Path) (h : Fin 2) (u : Dat k) (j : Fin (D - 6 * 2 ^ k)) :
    S.lvl x h u ≠ S.unusedLvl j := by
  simp [lvl, unusedLvl]

@[simp] theorem unusedLvl_ne_lvl (j : Fin (D - 6 * 2 ^ k)) (x : Path) (h : Fin 2) (u : Dat k) :
    S.unusedLvl j ≠ S.lvl x h u :=
  (S.lvl_ne_unusedLvl x h u j).symm

/-- Every level is a core level or an unused level. -/
theorem lvl_or_unusedLvl (i : Fin D) :
    (∃ x h u, i = S.lvl x h u) ∨ ∃ j, i = S.unusedLvl j := by
  rcases hi : S.e i with ⟨x, h, u⟩ | j
  · exact Or.inl ⟨x, h, u, (S.e.symm_apply_eq.2 hi.symm).symm⟩
  · exact Or.inr ⟨j, (S.e.symm_apply_eq.2 hi.symm).symm⟩

/-- Sums over `Fin D` split into the core levels and the unused levels. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Fin D → M) :
    ∑ i, f i = (∑ x, ∑ h, ∑ u, f (S.lvl x h u)) + ∑ j, f (S.unusedLvl j) := by
  rw [← S.e.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-! #### Coordinates -/

/-- The path of a level (`none` on the unused levels). -/
def path (i : Fin D) : Option Path := (S.e i).elim (fun a => some a.1) fun _ => none

/-- The qubit `h` of a level (`none` on the unused levels). -/
def qubit (i : Fin D) : Option (Fin 2) := (S.e i).elim (fun a => some a.2.1) fun _ => none

/-- The data of a level (`none` on the unused levels). -/
def data (i : Fin D) : Option (Dat k) := (S.e i).elim (fun a => some a.2.2) fun _ => none

/-- Replace the data of a core level by `u`; the unused levels are fixed. -/
def setData (i : Fin D) (u : Dat k) : Fin D :=
  (S.e i).elim (fun a => S.lvl a.1 a.2.1 u) fun _ => i

@[simp] theorem path_lvl (x : Path) (h : Fin 2) (u : Dat k) : S.path (S.lvl x h u) = some x := by
  simp [path]

@[simp] theorem path_unusedLvl (j : Fin (D - 6 * 2 ^ k)) : S.path (S.unusedLvl j) = none := by
  simp [path]

@[simp] theorem qubit_lvl (x : Path) (h : Fin 2) (u : Dat k) :
    S.qubit (S.lvl x h u) = some h := by
  simp [qubit]

@[simp] theorem qubit_unusedLvl (j : Fin (D - 6 * 2 ^ k)) : S.qubit (S.unusedLvl j) = none := by
  simp [qubit]

@[simp] theorem data_lvl (x : Path) (h : Fin 2) (u : Dat k) : S.data (S.lvl x h u) = some u := by
  simp [data]

@[simp] theorem data_unusedLvl (j : Fin (D - 6 * 2 ^ k)) : S.data (S.unusedLvl j) = none := by
  simp [data]

@[simp] theorem setData_lvl (x : Path) (h : Fin 2) (u v : Dat k) :
    S.setData (S.lvl x h u) v = S.lvl x h v := by
  simp [setData]

@[simp] theorem setData_unusedLvl (j : Fin (D - 6 * 2 ^ k)) (v : Dat k) :
    S.setData (S.unusedLvl j) v = S.unusedLvl j := by
  simp [setData]

theorem path_eq_none_iff {i : Fin D} : S.path i = none ↔ ∃ j, i = S.unusedLvl j := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;> simp

theorem path_eq_some_iff {i : Fin D} {x : Path} :
    S.path i = some x ↔ ∃ h u, i = S.lvl x h u := by
  rcases S.lvl_or_unusedLvl i with ⟨y, h, u, rfl⟩ | ⟨j, rfl⟩ <;> simp

theorem data_eq_none_iff {i : Fin D} : S.data i = none ↔ S.path i = none := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j, rfl⟩ <;> simp

/-- Lens law: `setData` writes the data field (and does nothing where there is none). -/
@[simp] theorem data_setData (i : Fin D) (u : Dat k) :
    S.data (S.setData i u) = (S.data i).map fun _ => u := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, v, rfl⟩ | ⟨j, rfl⟩ <;> simp

/-- Lens law: the last write wins. -/
@[simp] theorem setData_setData (i : Fin D) (u v : Dat k) :
    S.setData (S.setData i u) v = S.setData i v := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, w, rfl⟩ | ⟨j, rfl⟩ <;> simp

/-- Lens law: writing the current data changes nothing. -/
theorem setData_eq_self {i : Fin D} {u : Dat k} (hi : S.data i = some u) : S.setData i u = i := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, w, rfl⟩ | ⟨j, rfl⟩ <;> simp_all

/-- Levels without data are fixed by `setData`. -/
theorem setData_of_data_eq_none {i : Fin D} (hi : S.data i = none) (u : Dat k) :
    S.setData i u = i := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, w, rfl⟩ | ⟨j, rfl⟩ <;> simp_all

@[simp] theorem path_setData (i : Fin D) (u : Dat k) : S.path (S.setData i u) = S.path i := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, w, rfl⟩ | ⟨j, rfl⟩ <;> simp

@[simp] theorem qubit_setData (i : Fin D) (u : Dat k) : S.qubit (S.setData i u) = S.qubit i := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, w, rfl⟩ | ⟨j, rfl⟩ <;> simp

/-! #### Operators on `Fin D` -/

/-- The block-diagonal operator with block `X` on the core levels and `Y` on the unused
levels. -/
def blockOp (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.fromBlocks X 0 0 Y).submatrix S.e S.e

/-- `P ⊗ Q ⊗ A` on (path, qubit `h`, data); zero on the unused levels.  For example the
operator `|0⟩⟨1|_path ⊗ ρ` of LC C1 is `coreOp (Matrix.single .zero .one 1) 1 ρ`. -/
def coreOp (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  S.blockOp (P ⊗ₖ (Q ⊗ₖ A)) 0

/-- `Q` on the qubit `h`; the identity on the path, on the data and on the unused levels. -/
def qubitOp (Q : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  S.blockOp ((1 : Matrix Path Path ℂ) ⊗ₖ (Q ⊗ₖ (1 : Matrix (Dat k) (Dat k) ℂ))) 1

/-- `A` on the data (the output register `F`); the identity on the path, on the qubit and on
the unused levels.  This is the action of `TCRegisters`' `op1` at the output address. -/
def dataOp (A : Matrix (Dat k) (Dat k) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  S.blockOp ((1 : Matrix Path Path ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)) 1

/-- The projector `Π_x` on path `x` (zero on the unused levels). -/
def pathProj (x : Path) : Matrix (Fin D) (Fin D) ℂ := S.coreOp (Matrix.single x x 1) 1 1

/-- The projector `P_unused` on the unused levels. -/
def unusedProj : Matrix (Fin D) (Fin D) ℂ := S.blockOp 0 1

/-- `Z_h`: the Pauli `Z` on the qubit `h` (the identity on the unused levels). -/
def Zh : Matrix (Fin D) (Fin D) ℂ := S.qubitOp !![1, 0; 0, -1]

/-- `X_h`: the Pauli `X` on the qubit `h` (the identity on the unused levels). -/
def Xh : Matrix (Fin D) (Fin D) ℂ := S.qubitOp !![0, 1; 1, 0]

/-! #### `blockOp` -/

@[simp] theorem blockOp_apply_lvl_lvl (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ)
    (x : Path) (h : Fin 2) (u : Dat k) (x' : Path) (h' : Fin 2) (u' : Dat k) :
    S.blockOp X Y (S.lvl x h u) (S.lvl x' h' u') = X (x, h, u) (x', h', u') := by
  simp [blockOp]

@[simp] theorem blockOp_apply_lvl_unusedLvl (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ)
    (x : Path) (h : Fin 2) (u : Dat k) (j : Fin (D - 6 * 2 ^ k)) :
    S.blockOp X Y (S.lvl x h u) (S.unusedLvl j) = 0 := by
  simp [blockOp]

@[simp] theorem blockOp_apply_unusedLvl_lvl (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ)
    (j : Fin (D - 6 * 2 ^ k)) (x : Path) (h : Fin 2) (u : Dat k) :
    S.blockOp X Y (S.unusedLvl j) (S.lvl x h u) = 0 := by
  simp [blockOp]

@[simp] theorem blockOp_apply_unusedLvl_unusedLvl (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) (j j' : Fin (D - 6 * 2 ^ k)) :
    S.blockOp X Y (S.unusedLvl j) (S.unusedLvl j') = Y j j' := by
  simp [blockOp]

@[simp] theorem blockOp_mul (X X' : Matrix (Core k) (Core k) ℂ)
    (Y Y' : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) :
    S.blockOp X Y * S.blockOp X' Y' = S.blockOp (X * X') (Y * Y') := by
  simp [blockOp, fromBlocks_multiply]

@[simp] theorem blockOp_one : S.blockOp 1 1 = 1 := by
  simp [blockOp]

@[simp] theorem blockOp_zero : S.blockOp 0 0 = 0 := by
  ext i j
  simp [blockOp]

theorem blockOp_add (X X' : Matrix (Core k) (Core k) ℂ)
    (Y Y' : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) :
    S.blockOp (X + X') (Y + Y') = S.blockOp X Y + S.blockOp X' Y' := by
  ext i j
  simp only [blockOp, submatrix_apply, add_apply]
  cases S.e i <;> cases S.e j <;> simp

theorem blockOp_smul (c : ℂ) (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) :
    S.blockOp (c • X) (c • Y) = c • S.blockOp X Y := by
  ext i j
  simp only [blockOp, submatrix_apply, smul_apply]
  cases S.e i <;> cases S.e j <;> simp

@[simp] theorem conjTranspose_blockOp (X : Matrix (Core k) (Core k) ℂ)
    (Y : Matrix (Fin (D - 6 * 2 ^ k)) (Fin (D - 6 * 2 ^ k)) ℂ) :
    (S.blockOp X Y)ᴴ = S.blockOp Xᴴ Yᴴ := by
  simp [blockOp, fromBlocks_conjTranspose]

/-! #### `coreOp`, `qubitOp`, `dataOp` -/

@[simp] theorem coreOp_apply_lvl_lvl (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) (x : Path) (h : Fin 2) (u : Dat k) (x' : Path) (h' : Fin 2)
    (u' : Dat k) :
    S.coreOp P Q A (S.lvl x h u) (S.lvl x' h' u') = P x x' * (Q h h' * A u u') := by
  simp [coreOp]

@[simp] theorem coreOp_apply_unusedLvl_right (P : Matrix Path Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) (i : Fin D)
    (j : Fin (D - 6 * 2 ^ k)) : S.coreOp P Q A i (S.unusedLvl j) = 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j', rfl⟩ <;> simp [coreOp]

@[simp] theorem coreOp_apply_unusedLvl_left (P : Matrix Path Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) (j : Fin (D - 6 * 2 ^ k))
    (i : Fin D) : S.coreOp P Q A (S.unusedLvl j) i = 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨j', rfl⟩ <;> simp [coreOp]

@[simp] theorem coreOp_mul_coreOp (P P' : Matrix Path Path ℂ) (Q Q' : Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp P Q A * S.coreOp P' Q' A' = S.coreOp (P * P') (Q * Q') (A * A') := by
  simp only [coreOp, blockOp_mul, ← mul_kronecker_mul, mul_zero]

@[simp] theorem conjTranspose_coreOp (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : (S.coreOp P Q A)ᴴ = S.coreOp Pᴴ Qᴴ Aᴴ := by
  simp [coreOp, conjTranspose_kronecker]

@[simp] theorem coreOp_zero_left (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp 0 Q A = 0 := by
  simp [coreOp]

@[simp] theorem coreOp_zero_mid (P : Matrix Path Path ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp P 0 A = 0 := by
  simp [coreOp]

@[simp] theorem coreOp_zero_right (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    S.coreOp P Q (0 : Matrix (Dat k) (Dat k) ℂ) = 0 := by
  simp [coreOp]

theorem coreOp_add_left (P P' : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp (P + P') Q A = S.coreOp P Q A + S.coreOp P' Q A := by
  simp only [coreOp]
  rw [add_kronecker, ← blockOp_add, add_zero]

theorem coreOp_add_mid (P : Matrix Path Path ℂ) (Q Q' : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp P (Q + Q') A = S.coreOp P Q A + S.coreOp P Q' A := by
  simp only [coreOp]
  rw [add_kronecker, kronecker_add, ← blockOp_add, add_zero]

theorem coreOp_add_right (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp P Q (A + A') = S.coreOp P Q A + S.coreOp P Q A' := by
  simp only [coreOp]
  rw [kronecker_add, kronecker_add, ← blockOp_add, add_zero]

theorem coreOp_smul_left (c : ℂ) (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.coreOp (c • P) Q A = c • S.coreOp P Q A := by
  simp only [coreOp]
  rw [smul_kronecker, ← blockOp_smul, smul_zero]

theorem coreOp_smul_mid (c : ℂ) (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.coreOp P (c • Q) A = c • S.coreOp P Q A := by
  simp only [coreOp]
  rw [smul_kronecker, kronecker_smul, ← blockOp_smul, smul_zero]

theorem coreOp_smul_right (c : ℂ) (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.coreOp P Q (c • A) = c • S.coreOp P Q A := by
  simp only [coreOp]
  rw [kronecker_smul, kronecker_smul, ← blockOp_smul, smul_zero]

theorem qubitOp_apply_lvl_lvl (Q : Matrix (Fin 2) (Fin 2) ℂ) (x : Path) (h : Fin 2) (u : Dat k)
    (x' : Path) (h' : Fin 2) (u' : Dat k) :
    S.qubitOp Q (S.lvl x h u) (S.lvl x' h' u') = if x = x' ∧ u = u' then Q h h' else 0 := by
  by_cases hx : x = x' <;> by_cases hu : u = u' <;> simp [qubitOp, hx, hu]

@[simp] theorem qubitOp_apply_unusedLvl_unusedLvl (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (j j' : Fin (D - 6 * 2 ^ k)) :
    S.qubitOp Q (S.unusedLvl j) (S.unusedLvl j') = if j = j' then 1 else 0 := by
  simp [qubitOp, one_apply]

@[simp] theorem qubitOp_mul_qubitOp (Q Q' : Matrix (Fin 2) (Fin 2) ℂ) :
    S.qubitOp Q * S.qubitOp Q' = S.qubitOp (Q * Q') := by
  simp only [qubitOp, blockOp_mul, ← mul_kronecker_mul, mul_one]

@[simp] theorem qubitOp_one : S.qubitOp 1 = 1 := by
  simp only [qubitOp, one_kronecker_one, blockOp_one]

@[simp] theorem conjTranspose_qubitOp (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (S.qubitOp Q)ᴴ = S.qubitOp Qᴴ := by
  simp [qubitOp, conjTranspose_kronecker]

/-- `qubitOp Q = 1 ⊗ Q ⊗ 1 + P_unused`. -/
theorem qubitOp_eq (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    S.qubitOp Q = S.coreOp 1 Q 1 + S.unusedProj := by
  rw [qubitOp, coreOp, unusedProj, ← blockOp_add, add_zero, zero_add]

theorem dataOp_apply_lvl_lvl (A : Matrix (Dat k) (Dat k) ℂ) (x : Path) (h : Fin 2) (u : Dat k)
    (x' : Path) (h' : Fin 2) (u' : Dat k) :
    S.dataOp A (S.lvl x h u) (S.lvl x' h' u') = if x = x' ∧ h = h' then A u u' else 0 := by
  by_cases hx : x = x' <;> by_cases hh : h = h' <;> simp [dataOp, hx, hh]

@[simp] theorem dataOp_apply_unusedLvl_unusedLvl (A : Matrix (Dat k) (Dat k) ℂ)
    (j j' : Fin (D - 6 * 2 ^ k)) :
    S.dataOp A (S.unusedLvl j) (S.unusedLvl j') = if j = j' then 1 else 0 := by
  simp [dataOp, one_apply]

@[simp] theorem dataOp_mul_dataOp (A A' : Matrix (Dat k) (Dat k) ℂ) :
    S.dataOp A * S.dataOp A' = S.dataOp (A * A') := by
  simp only [dataOp, blockOp_mul, ← mul_kronecker_mul, mul_one]

@[simp] theorem dataOp_one : S.dataOp (1 : Matrix (Dat k) (Dat k) ℂ) = 1 := by
  simp only [dataOp, one_kronecker_one, blockOp_one]

@[simp] theorem conjTranspose_dataOp (A : Matrix (Dat k) (Dat k) ℂ) :
    (S.dataOp A)ᴴ = S.dataOp Aᴴ := by
  simp [dataOp, conjTranspose_kronecker]

/-- `dataOp A = 1 ⊗ 1 ⊗ A + P_unused`. -/
theorem dataOp_eq (A : Matrix (Dat k) (Dat k) ℂ) :
    S.dataOp A = S.coreOp 1 1 A + S.unusedProj := by
  rw [dataOp, coreOp, unusedProj, ← blockOp_add, add_zero, zero_add]

@[simp] theorem coreOp_mul_qubitOp (P : Matrix Path Path ℂ) (Q Q' : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.coreOp P Q A * S.qubitOp Q' = S.coreOp P (Q * Q') A := by
  simp only [coreOp, qubitOp, blockOp_mul, ← mul_kronecker_mul, mul_one]

@[simp] theorem qubitOp_mul_coreOp (P : Matrix Path Path ℂ) (Q Q' : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.qubitOp Q' * S.coreOp P Q A = S.coreOp P (Q' * Q) A := by
  simp only [coreOp, qubitOp, blockOp_mul, ← mul_kronecker_mul, one_mul, mul_zero]

@[simp] theorem coreOp_mul_dataOp (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : Matrix (Dat k) (Dat k) ℂ) : S.coreOp P Q A * S.dataOp A' = S.coreOp P Q (A * A') := by
  simp only [coreOp, dataOp, blockOp_mul, ← mul_kronecker_mul, mul_one]

@[simp] theorem dataOp_mul_coreOp (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : Matrix (Dat k) (Dat k) ℂ) : S.dataOp A' * S.coreOp P Q A = S.coreOp P Q (A' * A) := by
  simp only [coreOp, dataOp, blockOp_mul, ← mul_kronecker_mul, one_mul, mul_zero]

theorem commute_qubitOp_dataOp (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Dat k) (Dat k) ℂ) :
    Commute (S.qubitOp Q) (S.dataOp A) := by
  show S.qubitOp Q * S.dataOp A = S.dataOp A * S.qubitOp Q
  simp only [qubitOp, dataOp, blockOp_mul, ← mul_kronecker_mul, mul_one, one_mul]

/-! #### Projections -/

private theorem single_self_one_apply (x y y' : Path) :
    Matrix.single x x (1 : ℂ) y y' = if y = y' ∧ y = x then 1 else 0 := by
  rw [single_apply]
  by_cases h1 : x = y ∧ x = y'
  · rw [if_pos h1, if_pos ⟨h1.1.symm.trans h1.2, h1.1.symm⟩]
  · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.2.symm, h2.2.symm.trans h2.1⟩]

theorem pathProj_apply (x : Path) (i j : Fin D) :
    S.pathProj x i j = if i = j ∧ S.path i = some x then 1 else 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨y, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨y', h', u', rfl⟩ | ⟨b, rfl⟩
  · simp only [pathProj, coreOp_apply_lvl_lvl, single_self_one_apply, one_apply, lvl_inj,
      path_lvl, Option.some.injEq]
    split_ifs <;> first | (exfalso; tauto) | simp
  all_goals simp [pathProj]

theorem unusedProj_apply (i j : Fin D) :
    S.unusedProj i j = if i = j ∧ S.path i = none then 1 else 0 := by
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩ <;>
    simp [unusedProj, one_apply]

@[simp] theorem pathProj_mul_pathProj_self (x : Path) :
    S.pathProj x * S.pathProj x = S.pathProj x := by
  simp only [pathProj, coreOp_mul_coreOp, single_mul_single_same, mul_one]

theorem pathProj_mul_pathProj_of_ne {x y : Path} (hxy : x ≠ y) :
    S.pathProj x * S.pathProj y = 0 := by
  simp only [pathProj, coreOp_mul_coreOp]
  rw [single_mul_single_of_ne (1 : ℂ) x x y hxy, coreOp_zero_left]

@[simp] theorem unusedProj_mul_unusedProj : S.unusedProj * S.unusedProj = S.unusedProj := by
  simp only [unusedProj, blockOp_mul, mul_zero, mul_one]

@[simp] theorem coreOp_mul_unusedProj (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.coreOp P Q A * S.unusedProj = 0 := by
  simp only [coreOp, unusedProj, blockOp_mul, mul_zero, zero_mul, blockOp_zero]

@[simp] theorem unusedProj_mul_coreOp (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) : S.unusedProj * S.coreOp P Q A = 0 := by
  simp only [coreOp, unusedProj, blockOp_mul, mul_zero, zero_mul, blockOp_zero]

@[simp] theorem pathProj_mul_unusedProj (x : Path) : S.pathProj x * S.unusedProj = 0 :=
  S.coreOp_mul_unusedProj _ _ _

@[simp] theorem unusedProj_mul_pathProj (x : Path) : S.unusedProj * S.pathProj x = 0 :=
  S.unusedProj_mul_coreOp _ _ _

@[simp] theorem conjTranspose_pathProj (x : Path) : (S.pathProj x)ᴴ = S.pathProj x := by
  simp [pathProj]

@[simp] theorem conjTranspose_unusedProj : (S.unusedProj)ᴴ = S.unusedProj := by
  simp [unusedProj]

/-- `Σ_x Π_x + P_unused = 1`. -/
theorem sum_pathProj_add_unusedProj : (∑ x, S.pathProj x) + S.unusedProj = 1 := by
  have h1 : (∑ x : Path, Matrix.single x x (1 : ℂ)) = 1 := sum_single_one
  rw [Path.sum_univ] at h1 ⊢
  simp only [pathProj]
  rw [← coreOp_add_left, ← coreOp_add_left, h1, ← qubitOp_eq, qubitOp_one]

/-- `Π_0 + Π_1 + Π_⊥ + P_unused = 1` (the completeness relation used by `LCBell`). -/
theorem pathProj_three_add_unusedProj :
    S.pathProj .zero + S.pathProj .one + S.pathProj .bot + S.unusedProj = 1 := by
  have h := S.sum_pathProj_add_unusedProj
  rwa [Path.sum_univ] at h

theorem commute_qubitOp_pathProj (Q : Matrix (Fin 2) (Fin 2) ℂ) (x : Path) :
    Commute (S.qubitOp Q) (S.pathProj x) := by
  show S.qubitOp Q * S.pathProj x = S.pathProj x * S.qubitOp Q
  rw [pathProj, qubitOp_mul_coreOp, coreOp_mul_qubitOp, mul_one, one_mul]

theorem commute_dataOp_pathProj (A : Matrix (Dat k) (Dat k) ℂ) (x : Path) :
    Commute (S.dataOp A) (S.pathProj x) := by
  show S.dataOp A * S.pathProj x = S.pathProj x * S.dataOp A
  rw [pathProj, dataOp_mul_coreOp, coreOp_mul_dataOp, mul_one, one_mul]

theorem commute_qubitOp_unusedProj (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (S.qubitOp Q) S.unusedProj := by
  show S.qubitOp Q * S.unusedProj = S.unusedProj * S.qubitOp Q
  simp only [qubitOp, unusedProj, blockOp_mul, mul_zero, zero_mul, mul_one]

theorem commute_dataOp_unusedProj (A : Matrix (Dat k) (Dat k) ℂ) :
    Commute (S.dataOp A) S.unusedProj := by
  show S.dataOp A * S.unusedProj = S.unusedProj * S.dataOp A
  simp only [dataOp, unusedProj, blockOp_mul, mul_zero, zero_mul, mul_one]

/-! #### The qubit Paulis `Zh`, `Xh` -/

private theorem pauliZ_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliX_mul_self :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliZ_conjTranspose :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliX_conjTranspose :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem pauliZ_mul_pauliX_add :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] +
      !![0, 1; 1, 0] * !![1, 0; 0, -1] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem Zh_mul_Zh : S.Zh * S.Zh = 1 := by
  rw [Zh, qubitOp_mul_qubitOp, pauliZ_mul_self, qubitOp_one]

@[simp] theorem Xh_mul_Xh : S.Xh * S.Xh = 1 := by
  rw [Xh, qubitOp_mul_qubitOp, pauliX_mul_self, qubitOp_one]

@[simp] theorem conjTranspose_Zh : (S.Zh)ᴴ = S.Zh := by
  rw [Zh, conjTranspose_qubitOp, pauliZ_conjTranspose]

@[simp] theorem conjTranspose_Xh : (S.Xh)ᴴ = S.Xh := by
  rw [Xh, conjTranspose_qubitOp, pauliX_conjTranspose]

/-- `Z_h` and `X_h` anticommute on the core levels; both are the identity on the unused
levels. -/
theorem Zh_mul_Xh_add_Xh_mul_Zh : S.Zh * S.Xh + S.Xh * S.Zh = (2 : ℂ) • S.unusedProj := by
  rw [Zh, Xh, qubitOp_mul_qubitOp, qubitOp_mul_qubitOp, qubitOp_eq, qubitOp_eq,
    add_add_add_comm, ← coreOp_add_mid, pauliZ_mul_pauliX_add, coreOp_zero_mid, zero_add,
    two_smul]

theorem commute_Zh_pathProj (x : Path) : Commute S.Zh (S.pathProj x) :=
  S.commute_qubitOp_pathProj _ x

theorem commute_Xh_pathProj (x : Path) : Commute S.Xh (S.pathProj x) :=
  S.commute_qubitOp_pathProj _ x

end Sectors

end

end Indefinite.TC
