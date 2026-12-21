import Indefinite.LCBellA
import Indefinite.TCSectors

/-!
# Bell pairs and the private wire on the target space (`LCBell`)

Consumers import this module; it re-exports `LCBellA` (Bell vector, Bell projector, the private
wire on the data register) and adds the private wire as a box on `Fin D`, built from a sector
decomposition `S : TC.Sectors k D` (`n = 2^k`, `D ≥ 6n`).

**Paper.** Section 3, `sec:paths`, eq. `(private)`: "Whichever box acts first takes the data from
path 0 to path 1.  The second takes them back.  Each box stores its input and returns half of a
new Bell pair.  Its environment has two registers `u, v`, which exchange roles on the return
trip."  Section 3, `sec:causal`: the boxes may also "stop the trip early on a third path `⊥`, for
a total dimension of `6n`".  Appendix B, `app:variation`: eq. `(pad)` (the block between the
paths is transposed, `|i⟩⟨j| ↦ |j⟩⟨i|/n`) and eq. `(family)` (inputs already on `⊥` get an
orthogonal environment label and an action independent of all hidden gates).

**Plan.** Tier C outline 5.2, row `LCBell` ("`Sectors` moved to `TCSectors`;
`wireIso`, `wire_cross`, `wire_transfer`"), R7 and R13; lower-bound outline D3 (boxes, the
private wire), C1 (statement in 1.B, proof in 2.B: completeness, cross block, Bell-transfer form,
compression), (L3) and (H6) of 2.B, and 5.2 (`LCBell`).  Consumers: `TCRegisterOps`,
`LCInsertions`, `LCErrorTests`, `LCFamily1`, `LCFamily2`.

## Conventions

* `S.coreOp P Q A = P ⊗ Q ⊗ A` on (path, qubit `h`, data), `S.dataOp`, `S.pathProj`,
  `S.unusedProj` and `S.lvl` are those of `TCSectors`.  `n = 2^k`, written `(2 ^ k : ℂ)`.
* The private wire (D3) has the environment labels `WireLab k`: `wire u v` (the pair `(u, v)`
  shared by the two paths), `bot` and `unused`.  Its Kraus operators are
  * `wireKraus S (wire u v) = n^{-1/2} (|1⟩⟨0| ⊗ 1_h ⊗ |v⟩⟨u| + |0⟩⟨1| ⊗ 1_h ⊗ |u⟩⟨v|)`:
    outward (path 0 → 1) the input is stored in `u` and `(v, output)` is a fresh Bell pair; on
    the return (path 1 → 0) the input is stored in `v` and `(u, output)` is the fresh pair;
    the qubit `h` passes unchanged;
  * `wireKraus S bot = Π_⊥` and `wireKraus S unused = P_unused`: the identity, with a fixed
    orthogonal label, on inputs already on `⊥` and on the unused levels (FL-5).
* `wireIso S : Matrix (Fin D × WireLab k) (Fin D) ℂ` is the Stinespring isometry
  `∑_e K_e ⊗ |e⟩` (output first, label second).  It is `TC.stine (wireKraus S)` and
  `TC.krausOf (wireIso S) = wireKraus S` by `rfl` (`TCKraus`).  The channel of the wire is
  `ICO.EmbeddingChannels.krausChannel (wireKraus S) (wireKraus_complete S)`, whose map is
  `X ↦ ∑ e, wireKraus S e * X * (wireKraus S e)ᴴ` by `rfl`; the statements below use that sum.
* The branches of the wire are the data-level operators `wireOut (Dat k)` (outward) and
  `wireRet (Dat k)` (return) of `LCBellA` (`wireKraus_apply_out`, `wireKraus_apply_ret`).

## Main statements

* `wireKraus_complete`, `wireIso_isometry`: the private wire is a channel (C1);
* `wire_cross`, `wire_cross'`: C1 = `eq:pad` in Kraus form, `|0⟩⟨1| ⊗ Q ⊗ ρ ↦ |1⟩⟨0| ⊗ Q ⊗ ρᵀ/n`
  (and `0 ↔ 1`); `wire_diag_zero`, `wire_diag_one`: within a path the data are depolarised;
* `wire_transfer`, `wire_transfer_ret`: C1, Bell-transfer form, label by label
  (`(L_out ⊗ 1) V_out = (1 ⊗ Lᵀ_v) V_out`, and `u ↔ v` on the return);
* `wire_compression`: C1, a label operator `X` on `(u, v)` compresses to `n⁻¹ Tr_v X` on path-0
  inputs and to `n⁻¹ Tr_u X` on path-1 inputs;
* `wireKraus_mul_pathProj_bot`, `wireKraus_mul_unusedProj`: the action on `⊥` and on the unused
  levels; `partialTraceB_wireIso`: the Kraus sum is "apply `wireIso S`, trace out the label".

## Proof route

Operator algebra with the `TCSectors` simp set (`coreOp_mul_coreOp`, `conjTranspose_coreOp`,
`coreOp_add_*`, `coreOp_smul_*`, `coreOp_mul_unusedProj`, `pathProj`, `dataOp_mul_coreOp`) and
`Matrix.single_mul_single_same`, `Matrix.single_mul_single_of_ne`, `Matrix.matrix_eq_sum_single`;
the scalar is `star c * c = (2 ^ k)⁻¹` for `c = (√(2^k))⁻¹`
(`LCBellAAux.ofReal_inv_sqrt_mul_self`).  Sums over the labels split by `WireLab.sum_univ`.
`wireKraus_complete` ends with `TC.Sectors.pathProj_three_add_unusedProj`.  The entry lemmas use
`TC.card_dat`.  Private helpers go in the namespace `Indefinite.LC.LCBellAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix

namespace Indefinite.LC
noncomputable section

/-! ### Environment labels of the private wire -/

/-- The environment labels of the private wire (D3): the pair `(u, v)` shared by the two paths,
and one fixed label each for inputs on `⊥` and on the unused levels. -/
inductive WireLab (k : ℕ) : Type
  /-- The label `(u, v)`: outward, `u` holds the input and `v` the fresh half; on the return,
  `v` holds the input and `u` the fresh half. -/
  | wire (u v : TC.Dat k)
  /-- The label of inputs already on path `⊥`. -/
  | bot
  /-- The label of inputs on the unused levels. -/
  | unused
  deriving DecidableEq, Fintype

namespace LCBellAux

/-- `WireLab k ≃ (Dat k × Dat k) ⊕ (Unit ⊕ Unit)`. -/
def wireLabEquiv (k : ℕ) : WireLab k ≃ (TC.Dat k × TC.Dat k) ⊕ (Unit ⊕ Unit) where
  toFun e := match e with
    | .wire u v => Sum.inl (u, v)
    | .bot => Sum.inr (Sum.inl ())
    | .unused => Sum.inr (Sum.inr ())
  invFun s := match s with
    | Sum.inl p => .wire p.1 p.2
    | Sum.inr (Sum.inl _) => .bot
    | Sum.inr (Sum.inr _) => .unused
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with p | x | x <;> rfl

end LCBellAux

namespace WireLab

/-- Sums over the wire labels. -/
theorem sum_univ {k : ℕ} {M : Type*} [AddCommMonoid M] (f : WireLab k → M) :
    ∑ e, f e = (∑ u, ∑ v, f (wire u v)) + f bot + f unused := by
  have hU : ∀ g : Unit → M, ∑ a, g a = g () := fun g => Fintype.sum_unique g
  rw [← (LCBellAux.wireLabEquiv k).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hU, hU, ← add_assoc]
  rfl

end WireLab

/-! ### The private wire on `Fin D` -/

variable {k D : ℕ}

/-- The Kraus operators of the private wire on `Fin D` (D3, `eq:private`):
`K_{(u,v)} = n^{-1/2} (|1, v⟩⟨0, u| + |0, u⟩⟨1, v|) ⊗ 1_h`, `K_bot = Π_⊥`,
`K_unused = P_unused`. -/
def wireKraus (S : TC.Sectors k D) : WireLab k → Matrix (Fin D) (Fin D) ℂ
  | .wire u v => (Real.sqrt (2 ^ k) : ℂ)⁻¹ •
      (S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v u 1) +
        S.coreOp (Matrix.single .zero .one 1) 1 (Matrix.single u v 1))
  | .bot => S.pathProj .bot
  | .unused => S.unusedProj

/-- The Stinespring isometry of the private wire, `V = ∑_e K_e ⊗ |e⟩` (output first, label
second; this is `TC.stine (wireKraus S)`). -/
def wireIso (S : TC.Sectors k D) : Matrix (Fin D × WireLab k) (Fin D) ℂ :=
  Matrix.of fun p x => wireKraus S p.2 p.1 x

section Wire

variable (S : TC.Sectors k D)

theorem wireKraus_wire (u v : TC.Dat k) :
    wireKraus S (.wire u v) = (Real.sqrt (2 ^ k) : ℂ)⁻¹ •
      (S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v u 1) +
        S.coreOp (Matrix.single .zero .one 1) 1 (Matrix.single u v 1)) :=
  rfl

@[simp]
theorem wireKraus_bot : wireKraus S .bot = S.pathProj .bot :=
  rfl

@[simp]
theorem wireKraus_unused : wireKraus S .unused = S.unusedProj :=
  rfl

@[simp]
theorem wireIso_apply (y : Fin D) (e : WireLab k) (x : Fin D) :
    wireIso S (y, e) x = wireKraus S e y x :=
  rfl

namespace LCBellAux

/-- `(card (Dat k))^{-1/2} = (2^k)^{-1/2}`. -/
theorem inv_sqrt_card_dat :
    (Real.sqrt (Fintype.card (TC.Dat k)) : ℂ)⁻¹ = (Real.sqrt (2 ^ k) : ℂ)⁻¹ := by
  rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]

/-- `((2^k)^{-1/2})² = (2^k)⁻¹`. -/
theorem sq_inv_sqrt_two_pow :
    (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹ = (2 ^ k : ℂ)⁻¹ := by
  rw [LCBellAAux.ofReal_inv_sqrt_mul_self (pow_nonneg zero_le_two k), Complex.ofReal_pow,
    Complex.ofReal_ofNat]

/-- `coreOp` commutes with finite sums in the data slot. -/
theorem coreOp_sum_right (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {β : Type*} (s : Finset β) (f : β → Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    S.coreOp P Q (∑ a ∈ s, f a) = ∑ a ∈ s, S.coreOp P Q (f a) :=
  map_sum (AddMonoidHom.mk' (S.coreOp P Q) (S.coreOp_add_right P Q)) f s

/-- Products of matrix units on the path register. -/
theorem single_mul_single_path (i j j' l : TC.Path) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h
    exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

/-- The Kraus operators of the wire are Hermitian. -/
theorem conjTranspose_wireKraus (e : WireLab k) : (wireKraus S e)ᴴ = wireKraus S e := by
  cases e with
  | wire u v =>
    simp only [wireKraus_wire, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
      Matrix.conjTranspose_one, LCBellAAux.star_inv_sqrt]
    rw [add_comm]
  | bot => simp only [wireKraus_bot, TC.Sectors.conjTranspose_pathProj]
  | unused => simp only [wireKraus_unused, TC.Sectors.conjTranspose_unusedProj]

/-- Conjugating a core operator by the Kraus operator with label `(u, v)`. -/
theorem wireKraus_conj (u v : TC.Dat k) (P : Matrix TC.Path TC.Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    wireKraus S (.wire u v) * S.coreOp P Q ρ * (wireKraus S (.wire u v))ᴴ =
      (2 ^ k : ℂ)⁻¹ •
        (S.coreOp (Matrix.single TC.Path.one TC.Path.zero (P TC.Path.zero TC.Path.one)) Q
            (Matrix.single v u (ρ u v)) +
          S.coreOp (Matrix.single TC.Path.one TC.Path.one (P TC.Path.zero TC.Path.zero)) Q
            (Matrix.single v v (ρ u u)) +
          S.coreOp (Matrix.single TC.Path.zero TC.Path.zero (P TC.Path.one TC.Path.one)) Q
            (Matrix.single u u (ρ v v)) +
          S.coreOp (Matrix.single TC.Path.zero TC.Path.one (P TC.Path.one TC.Path.zero)) Q
            (Matrix.single u v (ρ v u))) := by
  rw [conjTranspose_wireKraus, wireKraus_wire, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, sq_inv_sqrt_two_pow]
  congr 1
  simp only [add_mul, mul_add, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_mul_single,
    one_mul, mul_one]
  all_goals abel

/-- Conjugating a core operator by the Kraus operator `Π_⊥`. -/
theorem wireKraus_bot_conj (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    wireKraus S .bot * S.coreOp P Q ρ * (wireKraus S .bot)ᴴ =
      S.coreOp (Matrix.single TC.Path.bot TC.Path.bot (P TC.Path.bot TC.Path.bot)) Q ρ := by
  rw [wireKraus_bot, TC.Sectors.conjTranspose_pathProj]
  simp only [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_mul_single,
    one_mul, mul_one]

/-- Conjugating a core operator by the Kraus operator `P_unused` gives `0`. -/
theorem wireKraus_unused_conj (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    wireKraus S .unused * S.coreOp P Q ρ * (wireKraus S .unused)ᴴ = 0 := by
  rw [wireKraus_unused, TC.Sectors.unusedProj_mul_coreOp, zero_mul]

/-- `K_{(u,v)}ᴴ K_{(u',v')}`. -/
theorem conjTranspose_wireKraus_mul_wireKraus (u v u' v' : TC.Dat k) :
    (wireKraus S (.wire u v))ᴴ * wireKraus S (.wire u' v') =
      (2 ^ k : ℂ)⁻¹ •
        (S.coreOp (Matrix.single TC.Path.one TC.Path.one 1) 1
            (Matrix.single v u (1 : ℂ) * Matrix.single u' v' 1) +
          S.coreOp (Matrix.single TC.Path.zero TC.Path.zero 1) 1
            (Matrix.single u v (1 : ℂ) * Matrix.single v' u' 1)) := by
  rw [conjTranspose_wireKraus, wireKraus_wire, wireKraus_wire, smul_mul_assoc, mul_smul_comm,
    smul_smul, sq_inv_sqrt_two_pow]
  congr 1
  simp only [add_mul, mul_add, TC.Sectors.coreOp_mul_coreOp, single_mul_single_path, if_true,
    if_false, reduceCtorEq, mul_one, TC.Sectors.coreOp_zero_left, zero_add, add_zero]
  all_goals abel

/-- `K_{(u,w)} Π_0 = n^{-1/2} |1⟩⟨0| ⊗ 1 ⊗ |w⟩⟨u|`. -/
theorem wireKraus_mul_pathProj_zero (u w : TC.Dat k) :
    wireKraus S (.wire u w) * S.pathProj .zero =
      (Real.sqrt (2 ^ k) : ℂ)⁻¹ •
        S.coreOp (Matrix.single TC.Path.one TC.Path.zero 1) 1 (Matrix.single w u 1) := by
  simp only [wireKraus_wire, TC.Sectors.pathProj, smul_mul_assoc, add_mul,
    TC.Sectors.coreOp_mul_coreOp, single_mul_single_path, if_true, if_false, reduceCtorEq,
    mul_one, TC.Sectors.coreOp_zero_left, add_zero]

/-- `K_{(w,v)} Π_1 = n^{-1/2} |0⟩⟨1| ⊗ 1 ⊗ |w⟩⟨v|`. -/
theorem wireKraus_mul_pathProj_one (v w : TC.Dat k) :
    wireKraus S (.wire w v) * S.pathProj .one =
      (Real.sqrt (2 ^ k) : ℂ)⁻¹ •
        S.coreOp (Matrix.single TC.Path.zero TC.Path.one 1) 1 (Matrix.single w v 1) := by
  simp only [wireKraus_wire, TC.Sectors.pathProj, smul_mul_assoc, add_mul,
    TC.Sectors.coreOp_mul_coreOp, single_mul_single_path, if_true, if_false, reduceCtorEq,
    mul_one, TC.Sectors.coreOp_zero_left, zero_add]

/-- `L |v⟩⟨u| = ∑_w L_{w v} |w⟩⟨u|`. -/
theorem mul_single_eq_sum (L : Matrix (TC.Dat k) (TC.Dat k) ℂ) (v u : TC.Dat k) :
    L * Matrix.single v u (1 : ℂ) = ∑ w, L w v • Matrix.single w u (1 : ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_eq_single v, Finset.sum_eq_single a]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, true_and]
  · intro w _ hw
    rw [Matrix.smul_apply, Matrix.single_apply,
      if_neg (show ¬(w = a ∧ u = b) from fun h => hw h.1), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [Matrix.single_apply, if_neg (show ¬(v = j ∧ u = b) from fun h => hj h.1.symm),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `ρᵀ = ∑_{u,v} ρ_{u v} |v⟩⟨u|`. -/
theorem transpose_eq_sum_single (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ρᵀ = ∑ u, ∑ v, Matrix.single v u (ρ u v) := by
  rw [Finset.sum_comm]
  exact Matrix.matrix_eq_sum_single ρᵀ

/-- `ρᵀ = ∑_{u,v} ρ_{v u} |u⟩⟨v|`. -/
theorem transpose_eq_sum_single' (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ρᵀ = ∑ u, ∑ v, Matrix.single u v (ρ v u) :=
  Matrix.matrix_eq_sum_single ρᵀ

/-- `∑_v c |v⟩⟨v| = c 1`. -/
theorem sum_single_self (c : ℂ) :
    ∑ v : TC.Dat k, Matrix.single v v c = c • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  have h1 : ∑ v : TC.Dat k, Matrix.single v v (1 : ℂ) = 1 := Matrix.sum_single_one
  rw [← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- A sum of `n = 2^k` equal terms. -/
theorem card_dat_smul (A : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ _u : TC.Dat k, A = (2 ^ k : ℂ) • A := by
  rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    Nat.cast_ofNat]

theorem sum_sum_single_inner (c : ℂ) :
    ∑ _u : TC.Dat k, ∑ v : TC.Dat k, Matrix.single v v c =
      ((2 ^ k : ℂ) * c) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  rw [sum_single_self, card_dat_smul, smul_smul]

theorem sum_sum_single_outer (c : ℂ) :
    ∑ u : TC.Dat k, ∑ _v : TC.Dat k, Matrix.single u u c =
      ((2 ^ k : ℂ) * c) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  rw [Finset.sum_comm]
  exact sum_sum_single_inner c

/-- `∑_{u,v} ρ_{u u} |v⟩⟨v| = Tr ρ · 1`. -/
theorem sum_single_diag (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ u, ∑ v, Matrix.single v v (ρ u u) = ρ.trace • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  simp only [sum_single_self, Matrix.trace, Matrix.diag_apply, ← Finset.sum_smul]

/-- `∑_{u,v} ρ_{v v} |u⟩⟨u| = Tr ρ · 1`. -/
theorem sum_single_diag' (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ u, ∑ v, Matrix.single u u (ρ v v) = ρ.trace • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) := by
  rw [Finset.sum_comm]
  exact sum_single_diag ρ

/-- Entries of a product of two matrix units on the data register. -/
theorem single_mul_single_one_apply (u v v' u' a b : TC.Dat k) :
    (Matrix.single u v (1 : ℂ) * Matrix.single v' u' (1 : ℂ)) a b =
      if u = a ∧ v = v' ∧ u' = b then 1 else 0 := by
  by_cases h2 : v = v'
  · rw [← h2, Matrix.single_mul_single_same, mul_one, Matrix.single_apply]
    simp only [true_and]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h2, Matrix.zero_apply,
      if_neg (show ¬(u = a ∧ v = v' ∧ u' = b) from fun h => h2 h.2.1)]

/-- The path-0 compression of a label operator: `n⁻¹ Tr_v X`. -/
theorem compression_data_B (X : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) :
    ∑ u, ∑ v, ∑ u', ∑ v', (X (u, v) (u', v') * (2 ^ k : ℂ)⁻¹) •
        (Matrix.single u v (1 : ℂ) * Matrix.single v' u' 1) =
      (2 ^ k : ℂ)⁻¹ • QIT.partialTraceB X := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_mul_single_one_apply]
  dsimp only [QIT.partialTraceB]
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single b, Finset.sum_eq_single v]
    · rw [if_pos (show a = a ∧ v = v ∧ b = b from ⟨rfl, rfl, rfl⟩), mul_one, mul_comm]
    · intro v' _ hv'
      rw [if_neg (show ¬(a = a ∧ v = v' ∧ b = b) from fun h => hv' h.2.1.symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun v' _ => by
        rw [if_neg (show ¬(a = a ∧ v = v' ∧ u' = b) from fun h => hu' h.2.2), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u' _ =>
      Finset.sum_eq_zero fun v' _ => by
        rw [if_neg (show ¬(u = a ∧ v = v' ∧ u' = b) from fun h => hu h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The path-1 compression of a label operator: `n⁻¹ Tr_u X`. -/
theorem compression_data_A (X : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) :
    ∑ u, ∑ v, ∑ u', ∑ v', (X (u, v) (u', v') * (2 ^ k : ℂ)⁻¹) •
        (Matrix.single v u (1 : ℂ) * Matrix.single u' v' 1) =
      (2 ^ k : ℂ)⁻¹ • QIT.partialTraceA X := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_mul_single_one_apply]
  dsimp only [QIT.partialTraceA]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single u, Finset.sum_eq_single b]
  · rw [if_pos (show a = a ∧ u = u ∧ b = b from ⟨rfl, rfl, rfl⟩), mul_one, mul_comm]
  · intro v' _ hv'
    rw [if_neg (show ¬(a = a ∧ u = u ∧ v' = b) from fun h => hv' h.2.2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun v' _ => by
      rw [if_neg (show ¬(a = a ∧ u = u' ∧ v' = b) from fun h => hu' h.2.1.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by
      rw [if_neg (show ¬(v = a ∧ u = u' ∧ v' = b) from fun h => hv h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LCBellAux

/-- The outward branch, entrywise: from `|0, h, x⟩` to `|1, h', y⟩` with label `(u, v)` the
amplitude is that of `wireOut` (and `0` unless `h' = h`). -/
theorem wireKraus_apply_out (u v : TC.Dat k) (h' : Fin 2) (y : TC.Dat k) (h : Fin 2)
    (x : TC.Dat k) :
    wireKraus S (.wire u v) (S.lvl .one h' y) (S.lvl .zero h x) =
      if h' = h then wireOut (TC.Dat k) (y, (u, v)) x else 0 := by
  rw [wireKraus_wire, Matrix.smul_apply, Matrix.add_apply, TC.Sectors.coreOp_apply_lvl_lvl,
    TC.Sectors.coreOp_apply_lvl_lvl, wireOut_apply, LCBellAux.inv_sqrt_card_dat]
  by_cases hh : h' = h <;> by_cases hu : u = x <;> by_cases hv : v = y <;>
    simp [Matrix.single_apply, Matrix.one_apply, hh, hu, hv]

/-- The return branch, entrywise: from `|1, h, x⟩` to `|0, h', y⟩` with label `(u, v)` the
amplitude is that of `wireRet` (and `0` unless `h' = h`). -/
theorem wireKraus_apply_ret (u v : TC.Dat k) (h' : Fin 2) (y : TC.Dat k) (h : Fin 2)
    (x : TC.Dat k) :
    wireKraus S (.wire u v) (S.lvl .zero h' y) (S.lvl .one h x) =
      if h' = h then wireRet (TC.Dat k) (y, (u, v)) x else 0 := by
  rw [wireKraus_wire, Matrix.smul_apply, Matrix.add_apply, TC.Sectors.coreOp_apply_lvl_lvl,
    TC.Sectors.coreOp_apply_lvl_lvl, wireRet_apply, LCBellAux.inv_sqrt_card_dat]
  by_cases hh : h' = h <;> by_cases hu : u = y <;> by_cases hv : v = x <;>
    simp [Matrix.single_apply, Matrix.one_apply, hh, hu, hv]

/-- The Kraus map of the wire is "apply `wireIso S`, then trace out the label". -/
theorem partialTraceB_wireIso (X : Matrix (Fin D) (Fin D) ℂ) :
    QIT.partialTraceB (wireIso S * X * (wireIso S)ᴴ) =
      ∑ e, wireKraus S e * X * (wireKraus S e)ᴴ := by
  ext i i'
  simp only [QIT.partialTraceB, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    wireIso_apply]

/-- C1: the private wire is a channel on `Fin D` (its Kraus family is complete). -/
theorem wireKraus_complete : ∑ e, (wireKraus S e)ᴴ * wireKraus S e = 1 := by
  have h2 : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hw : ∀ u v : TC.Dat k, (wireKraus S (.wire u v))ᴴ * wireKraus S (.wire u v) =
      S.coreOp (Matrix.single TC.Path.one TC.Path.one 1) 1
          (Matrix.single v v (2 ^ k : ℂ)⁻¹) +
        S.coreOp (Matrix.single TC.Path.zero TC.Path.zero 1) 1
          (Matrix.single u u (2 ^ k : ℂ)⁻¹) := by
    intro u v
    rw [LCBellAux.conjTranspose_wireKraus_mul_wireKraus, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one, smul_add, ← TC.Sectors.coreOp_smul_right,
      ← TC.Sectors.coreOp_smul_right, Matrix.smul_single, Matrix.smul_single, smul_eq_mul,
      mul_one]
  rw [WireLab.sum_univ]
  simp only [hw, Finset.sum_add_distrib, ← LCBellAux.coreOp_sum_right, wireKraus_bot,
    wireKraus_unused, TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
    TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.unusedProj_mul_unusedProj]
  rw [LCBellAux.sum_sum_single_inner, LCBellAux.sum_sum_single_outer, mul_inv_cancel₀ h2,
    one_smul, ← S.pathProj_three_add_unusedProj]
  simp only [TC.Sectors.pathProj]
  abel

/-- C1: `wireIso S` is an isometry. -/
theorem wireIso_isometry : (wireIso S)ᴴ * wireIso S = 1 := by
  rw [← wireKraus_complete S]
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wireIso_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- C1 (`eq:pad` in Kraus form): the block from path 1 to path 0 is transposed and scaled,
`|0⟩⟨1| ⊗ Q ⊗ ρ ↦ |1⟩⟨0| ⊗ Q ⊗ ρᵀ/n` (the qubit `h` passes unchanged). -/
theorem wire_cross (Q : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ e, wireKraus S e * S.coreOp (Matrix.single .zero .one 1) Q ρ * (wireKraus S e)ᴴ =
      S.coreOp (Matrix.single .one .zero 1) Q ((2 ^ k : ℂ)⁻¹ • ρᵀ) := by
  rw [WireLab.sum_univ, LCBellAux.transpose_eq_sum_single, TC.Sectors.coreOp_smul_right]
  simp only [LCBellAux.wireKraus_conj, LCBellAux.wireKraus_bot_conj,
    LCBellAux.wireKraus_unused_conj, Matrix.single_apply, and_self, and_true, and_false,
    if_true, if_false, reduceCtorEq, Matrix.single_zero, TC.Sectors.coreOp_zero_left, add_zero,
    LCBellAux.coreOp_sum_right, Finset.smul_sum]

/-- C1 with `0 ↔ 1`: `|1⟩⟨0| ⊗ Q ⊗ ρ ↦ |0⟩⟨1| ⊗ Q ⊗ ρᵀ/n`. -/
theorem wire_cross' (Q : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ e, wireKraus S e * S.coreOp (Matrix.single .one .zero 1) Q ρ * (wireKraus S e)ᴴ =
      S.coreOp (Matrix.single .zero .one 1) Q ((2 ^ k : ℂ)⁻¹ • ρᵀ) := by
  rw [WireLab.sum_univ, LCBellAux.transpose_eq_sum_single', TC.Sectors.coreOp_smul_right]
  simp only [LCBellAux.wireKraus_conj, LCBellAux.wireKraus_bot_conj,
    LCBellAux.wireKraus_unused_conj, Matrix.single_apply, and_self, and_true, and_false,
    if_true, if_false, reduceCtorEq, Matrix.single_zero, TC.Sectors.coreOp_zero_left, add_zero,
    zero_add, LCBellAux.coreOp_sum_right, Finset.smul_sum]

/-- Outward, the data are completely depolarised: `|0⟩⟨0| ⊗ Q ⊗ ρ ↦ |1⟩⟨1| ⊗ Q ⊗ av(ρ) I`. -/
theorem wire_diag_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ e, wireKraus S e * S.coreOp (Matrix.single .zero .zero 1) Q ρ * (wireKraus S e)ᴴ =
      S.coreOp (Matrix.single .one .one 1) Q
        ((ρ.trace / 2 ^ k) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)) := by
  rw [div_eq_inv_mul, ← smul_smul, ← LCBellAux.sum_single_diag ρ, TC.Sectors.coreOp_smul_right,
    WireLab.sum_univ]
  simp only [LCBellAux.wireKraus_conj, LCBellAux.wireKraus_bot_conj,
    LCBellAux.wireKraus_unused_conj, Matrix.single_apply, and_self, and_true, and_false,
    if_true, if_false, reduceCtorEq, Matrix.single_zero, TC.Sectors.coreOp_zero_left, add_zero,
    zero_add, LCBellAux.coreOp_sum_right, Finset.smul_sum]

/-- On the return the data are completely depolarised:
`|1⟩⟨1| ⊗ Q ⊗ ρ ↦ |0⟩⟨0| ⊗ Q ⊗ av(ρ) I`. -/
theorem wire_diag_one (Q : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    ∑ e, wireKraus S e * S.coreOp (Matrix.single .one .one 1) Q ρ * (wireKraus S e)ᴴ =
      S.coreOp (Matrix.single .zero .zero 1) Q
        ((ρ.trace / 2 ^ k) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)) := by
  rw [div_eq_inv_mul, ← smul_smul, ← LCBellAux.sum_single_diag' ρ, TC.Sectors.coreOp_smul_right,
    WireLab.sum_univ]
  simp only [LCBellAux.wireKraus_conj, LCBellAux.wireKraus_bot_conj,
    LCBellAux.wireKraus_unused_conj, Matrix.single_apply, and_self, and_true, and_false,
    if_true, if_false, reduceCtorEq, Matrix.single_zero, TC.Sectors.coreOp_zero_left, add_zero,
    zero_add, LCBellAux.coreOp_sum_right, Finset.smul_sum]

/-- On inputs already on `⊥` the wire is the identity with the label `bot` (FL-5). -/
theorem wireKraus_mul_pathProj_bot (e : WireLab k) :
    wireKraus S e * S.pathProj .bot = if e = .bot then S.pathProj .bot else 0 := by
  cases e with
  | wire u v =>
    simp only [wireKraus_wire, TC.Sectors.pathProj, smul_mul_assoc, add_mul,
      TC.Sectors.coreOp_mul_coreOp, LCBellAux.single_mul_single_path, reduceCtorEq, if_false,
      TC.Sectors.coreOp_zero_left, add_zero, smul_zero]
  | bot =>
    rw [if_pos rfl, wireKraus_bot, TC.Sectors.pathProj_mul_pathProj_self]
  | unused =>
    simp only [wireKraus_unused, TC.Sectors.unusedProj_mul_pathProj, reduceCtorEq, if_false]

/-- On the unused levels the wire is the identity with the label `unused` (FL-5). -/
theorem wireKraus_mul_unusedProj (e : WireLab k) :
    wireKraus S e * S.unusedProj = if e = .unused then S.unusedProj else 0 := by
  cases e with
  | wire u v =>
    simp only [wireKraus_wire, smul_mul_assoc, add_mul, TC.Sectors.coreOp_mul_unusedProj,
      add_zero, smul_zero, reduceCtorEq, if_false]
  | bot =>
    simp only [wireKraus_bot, TC.Sectors.pathProj_mul_unusedProj, reduceCtorEq, if_false]
  | unused =>
    rw [if_pos rfl, wireKraus_unused, TC.Sectors.unusedProj_mul_unusedProj]

/-- C1, Bell-transfer form on `Fin D`, outward branch, label by label: an operator `L` on the
output data equals `Lᵀ` on the fresh register `v` of the label,
`L_out K_{(u,v)} Π_0 = ∑_{v'} L_{v' v} K_{(u,v')} Π_0`; that is,
`(L_out ⊗ 1) V Π_0 = (1 ⊗ Lᵀ_v) V Π_0`. -/
theorem wire_transfer (L : Matrix (TC.Dat k) (TC.Dat k) ℂ) (u v : TC.Dat k) :
    S.dataOp L * wireKraus S (.wire u v) * S.pathProj .zero =
      ∑ v', L v' v • (wireKraus S (.wire u v') * S.pathProj .zero) := by
  have hK := LCBellAux.wireKraus_mul_pathProj_zero S u
  rw [mul_assoc, hK v, mul_smul_comm, TC.Sectors.dataOp_mul_coreOp, LCBellAux.mul_single_eq_sum,
    LCBellAux.coreOp_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hK w, TC.Sectors.coreOp_smul_right, smul_comm]

/-- C1, Bell-transfer form on `Fin D`, return branch (`u ↔ v`):
`L_out K_{(u,v)} Π_1 = ∑_{u'} L_{u' u} K_{(u',v)} Π_1`; that is,
`(L_out ⊗ 1) V Π_1 = (1 ⊗ Lᵀ_u) V Π_1`. -/
theorem wire_transfer_ret (L : Matrix (TC.Dat k) (TC.Dat k) ℂ) (u v : TC.Dat k) :
    S.dataOp L * wireKraus S (.wire u v) * S.pathProj .one =
      ∑ u', L u' u • (wireKraus S (.wire u' v) * S.pathProj .one) := by
  have hK := LCBellAux.wireKraus_mul_pathProj_one S v
  rw [mul_assoc, hK u, mul_smul_comm, TC.Sectors.dataOp_mul_coreOp, LCBellAux.mul_single_eq_sum,
    LCBellAux.coreOp_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hK w, TC.Sectors.coreOp_smul_right, smul_comm]

/-- C1, compression on `Fin D`: a label operator `X` on the wire labels `(u, v)`, that is
`Vᴴ (1 ⊗ X) V` restricted to the `wire` labels, compresses to `n⁻¹ Tr_v X` on path-0 inputs
(input stored in `u`) and to `n⁻¹ Tr_u X` on path-1 inputs (input stored in `v`). -/
theorem wire_compression (X : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) :
    ∑ u, ∑ v, ∑ u', ∑ v', X (u, v) (u', v') •
        ((wireKraus S (.wire u v))ᴴ * wireKraus S (.wire u' v')) =
      S.coreOp (Matrix.single .zero .zero 1) 1 ((2 ^ k : ℂ)⁻¹ • QIT.partialTraceB X) +
        S.coreOp (Matrix.single .one .one 1) 1 ((2 ^ k : ℂ)⁻¹ • QIT.partialTraceA X) := by
  have hterm : ∀ u v u' v' : TC.Dat k, X (u, v) (u', v') •
      ((wireKraus S (.wire u v))ᴴ * wireKraus S (.wire u' v')) =
        S.coreOp (Matrix.single TC.Path.one TC.Path.one 1) 1
            ((X (u, v) (u', v') * (2 ^ k : ℂ)⁻¹) •
              (Matrix.single v u (1 : ℂ) * Matrix.single u' v' 1)) +
          S.coreOp (Matrix.single TC.Path.zero TC.Path.zero 1) 1
            ((X (u, v) (u', v') * (2 ^ k : ℂ)⁻¹) •
              (Matrix.single u v (1 : ℂ) * Matrix.single v' u' 1)) := by
    intro u v u' v'
    rw [LCBellAux.conjTranspose_wireKraus_mul_wireKraus, smul_smul, smul_add,
      TC.Sectors.coreOp_smul_right, TC.Sectors.coreOp_smul_right]
  simp only [hterm, Finset.sum_add_distrib, ← LCBellAux.coreOp_sum_right]
  rw [LCBellAux.compression_data_B, LCBellAux.compression_data_A]
  exact add_comm _ _

end Wire

end
end Indefinite.LC
