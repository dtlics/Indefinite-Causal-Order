import Indefinite.LCBell
import Indefinite.LCHaar
import Indefinite.TCHaarBlocks
import Indefinite.TCGramBox

/-!
# The regime-1 box in Gram form (`LCFamily1A`)

The generic box of the regime-1 family (LC D11, LApp Def B.2) as a `TC.EnvBox` on `Fin D`:
environment labels, branches, environment vectors, the box with an activation coin, its
isometry (C25), continuity in the hidden gates, its Kraus operators label by label, and its
action on `⊥` and on the unused levels (FL-5).  `LCFamily1` builds the two-list family, the
`HasData` instance of the labels and the flows on top of it.

**Paper.** Appendix B, `sec:both` (`force.tex`): eq. `(family)` with the blocks `D L_0` and
`√p U_h Dᵀ L_1`, independent Haar pairs `U_0, U_1` at the boxes, failure to the third path with
the data erased, and overlap means `η X̄`, `η Ȳ` on the end indices and a common middle matrix
`Z` (indices reversed at one box), realised here by explicit row vectors instead of the
singular-value trick.  `app:locations` (`locations.tex`): `X, Y, Z` are the upper-left `n × n`
blocks of Haar unitaries of size `n + r_h` (`r_h = n` in `sec:both`, `r_h = ⌈ρn⌉` at fixed
error, where `p = 1` and there are no terminal rotations).  `app:separate` (`unequal.tex`): "activate
the second box with probability `r = c/b` independently at each call.  Otherwise it acts as the
identity."  `app:variation`, below eq. `(family)`: inputs already on `⊥` have an orthogonal
environment label and an action independent of all hidden gates.

**Plan.** Tier C outline 5.3, row `LCFamily1` (this file is its split-off generic part):
separate `(p_A, η_A)` and `(p_B, η_B)`, activation flag at `B` ([S4]), boxes as `EnvBox`, `⊥` and
unused levels independent of `θ` (FL-5).  lower-bound outline D11, C25, C28 and §5.4
(`LCFamily1`: `Lab1`, `envP`, `envC`, `envCB`, `envP_orthonormal`, `envC_orthonormal`,
`inner_envP_envC`, `boxA1_iso`); lower-bound appendix outline Def B.2, [L1] (`lowBoxA_complete`,
`cross_inner_A`, `cross_inner_B`, `envVec_orthonormal_within_path`) and [S4] (activation coins,
i.i.d. `Bernoulli(r)`, recorded).

## Conventions

* `n = 2^k`, data `TC.Dat k`; `κ` indexes the hidden rows (`r_h = |κ|`).  The hidden unitaries
  `X̂, Ẑ : U (Dat k ⊕ κ)` have the visible blocks `TC.block X̂` (upper left, indexed by `Dat k`).
* Labels `Lab1 k κ`: `tagP j v`, `tagC u a` (tagged), `core x y` (the untagged part, a basis of
  `ℂ^{n+r_h} ⊗ ℂ^{n+r_h}`), `fail u`, `idle` (inactive call), `bot`, `unused`.
* Environment vectors (D11): `envP η j v = √(1-η) |tagP j v⟩ + √η |core (inl j) (inl v)⟩` and
  `envC η X̂ Ẑ u a = √(1-η) |tagC u a⟩ + √η ∑_{x,y} X̂_{a x} conj(Ẑ_{u y}) |core x y⟩`, so that
  `⟨envP η j v | envC η X̂ Ẑ u a⟩ = η X_{aj} conj(Z_{uv})` (`inner_envP_envC`).  At `B` the return
  vector is `envC η Ŷ Ẑᵀ v g` (column `v` of `Ẑ`, D11's `e^B_C`), and
  `⟨envP η i u | envC η Ŷ Ẑᵀ v g⟩ = η Y_{gi} conj(Z_{uv})` (`inner_envP_envC_transpose`).
* The box `box1 S p η r X̂ Ẑ T` (`T = (T_0, T_1)` the terminal pair) has the branches `Br1 k`:
  * `out j v`: `√r n^{-1/2} |1⟩⟨0| ⊗ 1_h ⊗ |v⟩⟨j|`, environment vector `envP η j v`;
  * `ret u a`: `√r √p n^{-1/2} ∑_h |0⟩⟨1| ⊗ |h⟩⟨h| ⊗ T_h |a⟩⟨u|`, vector `envC η X̂ Ẑ u a`;
  * `fail u`: `√r √(1-p) |⊥⟩⟨1| ⊗ 1_h ⊗ |0⟩⟨u|` (data erased), vector `|fail u⟩`;
  * `idle`: `√(1-r) 1` (an inactive call acts as the identity), vector `|idle⟩`;
  * `bot`: `√r Π_⊥`, vector `|bot⟩`; `unused`: `√r P_unused`, vector `|unused⟩`.
  The qubit `h` passes unchanged on every branch (no flips).  Hence
  `V = √r V_act + √(1-r) (1 ⊗ |idle⟩)` with `V_act` the box at `r = 1`
  (`kraus_box1_of_ne_idle`, `kraus_box1_idle`): the activation coin is recorded in the label
  (`idle` or not), and its law is `Bernoulli(r)` at every call, whatever the input ([S4]).
  Box `A` is `r = 1` (its `idle` branch is `0`); box `B` has activation probability `r`.
* Real parameters enter through `Real.sqrt`; the isometry needs `p, η, r ∈ [0, 1]`.

## Main statements

* `Lab1.sum_univ`, `Br1.sum_univ`: sums over labels and branches;
* `envP_orthonormal`, `envC_orthonormal` (orthonormality within a path; uses the rows of `X̂`,
  `Ẑ`), `inner_envP_envC`, `inner_envP_envC_transpose` (D11's cross products, C28: "averaging
  multiplies the cross block by `η`");
* `box1_iso` (C25, LApp [L1]): the box is an isometry for every value of the hidden gates;
* `continuous_box1_iso`: the isometry is continuous in the hidden gates;
* `kraus_box1_tagP`, `kraus_box1_tagC`, `kraus_box1_core`, `kraus_box1_fail`, `kraus_box1_idle`,
  `kraus_box1_bot`, `kraus_box1_unused`: the Kraus operators label by label (the tagged events
  of C28 are the labels `tagP`, `tagC`);
* `kraus_box1_of_ne_idle`: activation, `K^{(r)}_l = √r K^{(1)}_l` for `l ≠ idle`;
* `kraus_box1_mul_pathProj_bot`, `kraus_box1_mul_unusedProj` (FL-5): on `⊥` and on the unused
  levels the Kraus operators do not depend on `p, η, X̂, Ẑ, T`.

## Proof route

* Orthonormality: expand the dot product over `Lab1.sum_univ`; the tag parts give `(1-η) δ δ`
  and the core parts `η δ δ` (rows of a unitary are orthonormal:
  `TC.sum_star_mul_row_unitary`); `√(1-η)² + √η² = 1` for `η ∈ [0,1]`
  (`Real.mul_self_sqrt`, `Complex.ofReal_mul`).
* `box1_iso`: first `r = 1` by `TC.EnvBox.iso_isometry_of_paths` with output labels `out ↦` path
  `1`, `ret ↦ 0`, `fail, bot ↦ ⊥`, `unused ↦ unused` and `idle` alone (its operator is `0`):
  branches with different output paths have orthogonal ranges (`coreOp_mul_coreOp`,
  `conjTranspose_coreOp`, `coreOp_mul_unusedProj`, `Matrix.single_mul_single_of_ne`), within a
  path the environment vectors are orthonormal, and `∑_b B_bᴴ B_b = Π_0 + p Π_1 + (1-p) Π_1 +
  Π_⊥ + P_unused = 1` (`T_hᴴ T_h = 1`, `∑_v |v⟩⟨v| = 1`, `S.pathProj_three_add_unusedProj`).  For
  general `r`, `TC.EnvBox.conjTranspose_iso_mul_iso`: the `idle` vector is orthogonal to all
  others, so the Gram sum is `r · (Gram sum at r = 1) + (1-r) · 1`.  The scalar
  `conj(√r n^{-1/2}) · √r n^{-1/2} = r / n` is as in `LCBellAux`.
* Kraus operators: `TC.EnvBox.kraus_apply` and `Br1.sum_univ`; only the branches whose vector
  has a component on the label survive.
* Continuity: `TC.EnvBox.continuous_iso`, `LC.continuous_pair_get`, `Continuous.matrix_elem`.
* FL-5: `coreOp_mul_coreOp` with `|x⟩⟨y| |⊥⟩⟨⊥| = 0` for `y ≠ ⊥`, `coreOp_mul_unusedProj`,
  `S.pathProj_mul_pathProj_of_ne` and the products of `unusedProj` with `pathProj`.

Private helpers go in the namespace `Indefinite.LC.LCFamily1Aux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix

namespace Indefinite.LC
noncomputable section

/-! ### Environment labels and branches -/

/-- The environment labels of the regime-1 boxes (D11, LApp Def B.2), shared by `A` and `B`.
`κ` indexes the hidden rows of the hidden unitaries (`r_h = |κ|`; `κ = Dat k` in `sec:both`). -/
inductive Lab1 (k : ℕ) (κ : Type) : Type
  /-- The tagged outward label `P:(j, v)`: the box stored its input `j`, `v` is the fresh
  index. -/
  | tagP (j v : TC.Dat k)
  /-- The tagged return label `C:(u, a)`: the box stored its input `u`, `a` is the fresh
  index. -/
  | tagC (u a : TC.Dat k)
  /-- The untagged labels: the basis `|x⟩ ⊗ |y⟩` of `ℂ^{n+r_h} ⊗ ℂ^{n+r_h}`. -/
  | core (x y : TC.Dat k ⊕ κ)
  /-- A failed return, diverted to `⊥` with the data erased; it stored its input `u`. -/
  | fail (u : TC.Dat k)
  /-- An inactive call (activation coin `0`): the call acts as the identity. -/
  | idle
  /-- An active call on an input already on path `⊥`. -/
  | bot
  /-- An active call on an unused level. -/
  | unused
  deriving DecidableEq, Fintype

namespace LCFamily1Aux

open TC

/-- `Lab1 k κ` decomposed into products and units, for splitting sums. -/
def lab1Equiv (k : ℕ) (κ : Type) :
    Lab1 k κ ≃ ((Dat k × Dat k) ⊕ (Dat k × Dat k)) ⊕
      (((Dat k ⊕ κ) × (Dat k ⊕ κ)) ⊕ (Dat k ⊕ (Unit ⊕ Unit ⊕ Unit))) where
  toFun l := match l with
    | .tagP j v => .inl (.inl (j, v))
    | .tagC u a => .inl (.inr (u, a))
    | .core x y => .inr (.inl (x, y))
    | .fail u => .inr (.inr (.inl u))
    | .idle => .inr (.inr (.inr (.inl ())))
    | .bot => .inr (.inr (.inr (.inr (.inl ()))))
    | .unused => .inr (.inr (.inr (.inr (.inr ()))))
  invFun s := match s with
    | .inl (.inl (j, v)) => .tagP j v
    | .inl (.inr (u, a)) => .tagC u a
    | .inr (.inl (x, y)) => .core x y
    | .inr (.inr (.inl u)) => .fail u
    | .inr (.inr (.inr (.inl _))) => .idle
    | .inr (.inr (.inr (.inr (.inl _)))) => .bot
    | .inr (.inr (.inr (.inr (.inr _)))) => .unused
  left_inv l := by cases l <;> rfl
  right_inv s := by
    rcases s with (⟨j, v⟩ | ⟨u, a⟩) | (⟨x, y⟩ | (u | (⟨⟩ | ⟨⟩ | ⟨⟩))) <;> rfl

theorem star_ofReal_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

theorem ofReal_sqrt_mul_star {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s : ℂ) * star (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [mul_comm]
  exact star_ofReal_sqrt_mul hs

theorem star_inv_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs]

theorem single_mul_single_path (i j j' l : Path) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem single_mul_single_fin2 (i j j' l : Fin 2) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem coreOp_sum_right {k D : ℕ} (S : Sectors k D) (P : Matrix Path Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) {β : Type*} (s : Finset β)
    (f : β → Matrix (Dat k) (Dat k) ℂ) :
    S.coreOp P Q (∑ a ∈ s, f a) = ∑ a ∈ s, S.coreOp P Q (f a) :=
  map_sum (AddMonoidHom.mk' (S.coreOp P Q) (S.coreOp_add_right P Q)) f s

theorem coreOp_sum_mid {k D : ℕ} (S : Sectors k D) (P : Matrix Path Path ℂ)
    (A : Matrix (Dat k) (Dat k) ℂ) {β : Type*} (s : Finset β)
    (f : β → Matrix (Fin 2) (Fin 2) ℂ) :
    S.coreOp P (∑ a ∈ s, f a) A = ∑ a ∈ s, S.coreOp P (f a) A :=
  map_sum (AddMonoidHom.mk' (fun Q => S.coreOp P Q A) (fun Q Q' => S.coreOp_add_mid P Q Q' A)) f s

theorem sum_single_dat {k : ℕ} (c : ℂ) :
    ∑ v : Dat k, Matrix.single v v c = c • (1 : Matrix (Dat k) (Dat k) ℂ) := by
  have h1 : ∑ v : Dat k, Matrix.single v v (1 : ℂ) = 1 := Matrix.sum_single_one
  rw [← h1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem card_dat_smul_mat {k : ℕ} (A : Matrix (Dat k) (Dat k) ℂ) :
    ∑ _u : Dat k, A = (2 ^ k : ℂ) • A := by
  rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    Nat.cast_ofNat]

theorem continuous_coreOp {k D : ℕ} {Θ : Type*} [TopologicalSpace Θ] (S : Sectors k D)
    (P : Matrix Path Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Θ → Matrix (Dat k) (Dat k) ℂ} (hA : Continuous A) :
    Continuous fun θ => S.coreOp P Q (A θ) := by
  refine continuous_matrix fun i j => ?_
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x', h', u', rfl⟩ | ⟨b, rfl⟩
    · simp only [Sectors.coreOp_apply_lvl_lvl]
      exact continuous_const.mul (continuous_const.mul (hA.matrix_elem u u'))
    · simp only [Sectors.coreOp_apply_unusedLvl_right]
      exact continuous_const
  · simp only [Sectors.coreOp_apply_unusedLvl_left]
    exact continuous_const

end LCFamily1Aux

namespace Lab1

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Sums over the labels. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Lab1 k κ → M) :
    ∑ l, f l = (∑ j, ∑ v, f (tagP j v)) + (∑ u, ∑ a, f (tagC u a)) +
      (∑ x, ∑ y, f (core x y)) + (∑ u, f (fail u)) + f idle + f bot + f unused := by
  have hU : ∀ g : Unit → M, ∑ a, g a = g () := fun g => Fintype.sum_unique g
  rw [← (LCFamily1Aux.lab1Equiv k κ).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, hU, hU, hU]
  simp only [LCFamily1Aux.lab1Equiv, Equiv.coe_fn_symm_mk]
  simp only [add_assoc]

end Lab1

/-- The branches of a regime-1 box, by input sector and output path (C25). -/
inductive Br1 (k : ℕ) : Type
  /-- Outward call `0 → 1`: input `j`, fresh index `v`. -/
  | out (j v : TC.Dat k)
  /-- Successful return `1 → 0`: input `u`, output `T_h |a⟩`. -/
  | ret (u a : TC.Dat k)
  /-- Failed return `1 → ⊥`: input `u`, the data are erased. -/
  | fail (u : TC.Dat k)
  /-- Inactive call: the identity. -/
  | idle
  /-- Active call on `⊥`: the identity on `⊥`. -/
  | bot
  /-- Active call on the unused levels: the identity there. -/
  | unused
  deriving DecidableEq, Fintype

namespace LCFamily1Aux

/-- `Br1 k` decomposed into products and units, for splitting sums. -/
def br1Equiv (k : ℕ) :
    Br1 k ≃ ((TC.Dat k × TC.Dat k) ⊕ (TC.Dat k × TC.Dat k)) ⊕
      (TC.Dat k ⊕ (Unit ⊕ Unit ⊕ Unit)) where
  toFun b := match b with
    | .out j v => .inl (.inl (j, v))
    | .ret u a => .inl (.inr (u, a))
    | .fail u => .inr (.inl u)
    | .idle => .inr (.inr (.inl ()))
    | .bot => .inr (.inr (.inr (.inl ())))
    | .unused => .inr (.inr (.inr (.inr ())))
  invFun s := match s with
    | .inl (.inl (j, v)) => .out j v
    | .inl (.inr (u, a)) => .ret u a
    | .inr (.inl u) => .fail u
    | .inr (.inr (.inl _)) => .idle
    | .inr (.inr (.inr (.inl _))) => .bot
    | .inr (.inr (.inr (.inr _))) => .unused
  left_inv b := by cases b <;> rfl
  right_inv s := by
    rcases s with (⟨j, v⟩ | ⟨u, a⟩) | (u | (⟨⟩ | ⟨⟩ | ⟨⟩)) <;> rfl

end LCFamily1Aux

/-- Sums over the branches. -/
theorem Br1.sum_univ {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Br1 k → M) :
    ∑ b, f b = (∑ j, ∑ v, f (.out j v)) + (∑ u, ∑ a, f (.ret u a)) + (∑ u, f (.fail u)) +
      f .idle + f .bot + f .unused := by
  have hU : ∀ g : Unit → M, ∑ a, g a = g () := fun g => Fintype.sum_unique g
  rw [← (LCFamily1Aux.br1Equiv k).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, hU, hU, hU]
  simp only [LCFamily1Aux.br1Equiv, Equiv.coe_fn_symm_mk]
  simp only [add_assoc]

/-! ### Environment vectors -/

section Env

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The untagged part `∑_{x,y} f x y |core x y⟩` of an environment vector. -/
def coreVec (f : TC.Dat k ⊕ κ → TC.Dat k ⊕ κ → ℂ) : Lab1 k κ → ℂ
  | .core x y => f x y
  | _ => 0

/-- The outward environment vector of D11,
`e_P(j, v) = √(1-η) |tagP j v⟩ + √η (e_j ⊗ e_v)`. -/
def envP (η : ℝ) (j v : TC.Dat k) : Lab1 k κ → ℂ :=
  (Real.sqrt (1 - η) : ℂ) • (Pi.single (Lab1.tagP j v) 1 : Lab1 k κ → ℂ) +
    (Real.sqrt η : ℂ) • coreVec fun x y => if x = .inl j ∧ y = .inl v then 1 else 0

/-- The return environment vector of D11,
`e_C(u, a) = √(1-η) |tagC u a⟩ + √η (X̂_{a,·} ⊗ conj Ẑ_{u,·})`: row `a` of `X̂` and the
conjugate of row `u` of `Ẑ`.  Box `B` uses it with `Ŷ` and `Ẑᵀ` (column `v` of `Ẑ`). -/
def envC (η : ℝ) (X Z : U (TC.Dat k ⊕ κ)) (u a : TC.Dat k) : Lab1 k κ → ℂ :=
  (Real.sqrt (1 - η) : ℂ) • (Pi.single (Lab1.tagC u a) 1 : Lab1 k κ → ℂ) +
    (Real.sqrt η : ℂ) • coreVec fun x y =>
      (X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
        star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)

/-- The return environment vector of box `B` (D11's `e^B_C(v, g)`):
`√(1-η) |tagC v g⟩ + √η (Ŷ_{g,·} ⊗ conj Ẑ_{·,v})`, i.e. `envC` with `Ẑᵀ`. -/
abbrev envCB (η : ℝ) (Y Z : U (TC.Dat k ⊕ κ)) (v g : TC.Dat k) : Lab1 k κ → ℂ :=
  envC η Y (Matrix.UnitaryGroup.transpose Z) v g

namespace LCFamily1Aux

/-- Inner product of two return vectors for arbitrary real `η` (used by `envC_orthonormal` and
by `LCFamily1.box1_centered`). -/
theorem envC_inner_any {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (η : ℝ)
    (X Z : U (TC.Dat k ⊕ κ)) (u a u' a' : TC.Dat k) :
    star (envC η X Z u a) ⬝ᵥ envC η X Z u' a' =
      (star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) +
        star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)) *
        if u = u' ∧ a = a' then 1 else 0 := by
  change ∑ l : Lab1 k κ, star (envC η X Z u a l) * envC η X Z u' a' l = _
  rw [Lab1.sum_univ]
  have htag : ∑ u₁ : TC.Dat k, ∑ a₁ : TC.Dat k,
      star (envC η X Z u a (.tagC u₁ a₁)) * envC η X Z u' a' (.tagC u₁ a₁) =
      star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) *
        if u = u' ∧ a = a' then 1 else 0 := by
    simp only [envC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec, mul_zero, add_zero,
      Pi.single_apply, Lab1.tagC.injEq]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single a]
      · by_cases hu : u = u' <;> by_cases ha : a = a' <;> simp [hu, ha]
      · intro a₁ _ ha₁
        simp [ha₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u₁ _ hu₁
      exact Finset.sum_eq_zero fun a₁ _ => by simp [hu₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcore : ∑ x : TC.Dat k ⊕ κ, ∑ y : TC.Dat k ⊕ κ,
      star (envC η X Z u a (.core x y)) * envC η X Z u' a' (.core x y) =
      star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) *
        if u = u' ∧ a = a' then 1 else 0 := by
    have hterm : ∀ (x y : TC.Dat k ⊕ κ),
        star (envC η X Z u a (.core x y)) * envC η X Z u' a' (.core x y) =
          (star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)) *
            ((star ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) x) *
                (X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a') x) *
              (star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u') y) *
                (Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) y)) := by
      intro x y
      simp only [envC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec,
        Pi.single_eq_of_ne (show Lab1.core x y ≠ Lab1.tagC u a by simp),
        Pi.single_eq_of_ne (show Lab1.core x y ≠ Lab1.tagC u' a' by simp),
        mul_zero, zero_add, star_mul', star_star]
      ring
    simp only [hterm, ← Finset.mul_sum]
    congr 1
    have hX : ∑ i : TC.Dat k ⊕ κ,
        star ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) i) *
          (X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a') i =
        if (Sum.inl a : TC.Dat k ⊕ κ) = Sum.inl a' then 1 else 0 := by
      simpa using TC.sum_star_mul_row_unitary X (Sum.inl a) (Sum.inl a')
    have hZ : ∑ i : TC.Dat k ⊕ κ,
        star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u') i) *
          (Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) i =
        if (Sum.inl u' : TC.Dat k ⊕ κ) = Sum.inl u then 1 else 0 := by
      simpa using TC.sum_star_mul_row_unitary Z (Sum.inl u') (Sum.inl u)
    rw [← Finset.sum_mul]
    calc (∑ i : TC.Dat k ⊕ κ,
          star ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) i) *
            (X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a') i) *
          (∑ i : TC.Dat k ⊕ κ,
            star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u') i) *
              (Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) i)
        = (if (Sum.inl a : TC.Dat k ⊕ κ) = Sum.inl a' then 1 else 0) *
            (if (Sum.inl u' : TC.Dat k ⊕ κ) = Sum.inl u then 1 else 0) :=
          congrArg₂ (· * ·) (by convert hX) (by convert hZ)
      _ = if u = u' ∧ a = a' then 1 else 0 := by
          by_cases hu : u = u' <;> by_cases ha : a = a' <;> simp [hu, ha, eq_comm]
  have hother : (∑ j : TC.Dat k, ∑ v : TC.Dat k,
        star (envC η X Z u a (.tagP j v)) * envC η X Z u' a' (.tagP j v)) = 0 ∧
      (∑ u₁ : TC.Dat k, star (envC η X Z u a (.fail u₁)) * envC η X Z u' a' (.fail u₁)) = 0 ∧
      star (envC η X Z u a .idle) * envC η X Z u' a' .idle = 0 ∧
      star (envC η X Z u a .bot) * envC η X Z u' a' .bot = 0 ∧
      star (envC η X Z u a .unused) * envC η X Z u' a' .unused = 0 := by
    simp [envC, coreVec]
  rw [htag, hcore, hother.1, hother.2.1, hother.2.2.1, hother.2.2.2.1, hother.2.2.2.2]
  ring

end LCFamily1Aux

/-- The outward vectors are orthonormal (D11; LApp `envVec_orthonormal_within_path`). -/
theorem envP_orthonormal {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (j v j' v' : TC.Dat k) :
    star (envP (κ := κ) η j v) ⬝ᵥ envP η j' v' = if j = j' ∧ v = v' then 1 else 0 := by
  change ∑ l : Lab1 k κ, star (envP η j v l) * envP η j' v' l = _
  rw [Lab1.sum_univ]
  have htag : ∑ j₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
      star (envP (κ := κ) η j v (Lab1.tagP j₁ v₁)) *
        envP (κ := κ) η j' v' (Lab1.tagP j₁ v₁) =
      ((1 - η : ℝ) : ℂ) * if j = j' ∧ v = v' then 1 else 0 := by
    simp only [envP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec, mul_zero, add_zero,
      Pi.single_apply, Lab1.tagP.injEq]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single v]
      · by_cases hj : j = j' <;> by_cases hv : v = v' <;>
          simp [hj, hv, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hη.2)]
      · intro v₁ _ hv₁; simp [hv₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j₁ _ hj₁
      exact Finset.sum_eq_zero fun v₁ _ => by simp [hj₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcore : ∑ x : TC.Dat k ⊕ κ, ∑ y : TC.Dat k ⊕ κ,
      star (envP (κ := κ) η j v (Lab1.core x y)) * envP η j' v' (Lab1.core x y) =
      (η : ℂ) * if j = j' ∧ v = v' then 1 else 0 := by
    simp only [envP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec, Pi.single_apply,
      reduceCtorEq, if_false, mul_zero, zero_add]
    rw [Finset.sum_eq_single (Sum.inl j)]
    · rw [Finset.sum_eq_single (Sum.inl v)]
      · by_cases hj : j = j' <;> by_cases hv : v = v' <;>
          simp [hj, hv, ← Complex.ofReal_mul, Real.mul_self_sqrt hη.1]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hother : (∑ u : TC.Dat k, ∑ a : TC.Dat k,
        star (envP (κ := κ) η j v (.tagC u a)) * envP (κ := κ) η j' v' (.tagC u a)) = 0 ∧
      (∑ u : TC.Dat k, star (envP (κ := κ) η j v (.fail u)) *
        envP (κ := κ) η j' v' (.fail u)) = 0 ∧
      star (envP (κ := κ) η j v .idle) * envP (κ := κ) η j' v' .idle = 0 ∧
      star (envP (κ := κ) η j v .bot) * envP (κ := κ) η j' v' .bot = 0 ∧
      star (envP (κ := κ) η j v .unused) * envP (κ := κ) η j' v' .unused = 0 := by
    simp [envP, coreVec]
  rw [htag, hcore, hother.1, hother.2.1, hother.2.2.1, hother.2.2.2.1, hother.2.2.2.2,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The return vectors are orthonormal, since the rows of `X̂` and of `Ẑ` are (D11; LApp
`envVec_orthonormal_within_path`). -/
theorem envC_orthonormal {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : U (TC.Dat k ⊕ κ))
    (u a u' a' : TC.Dat k) :
    star (envC η X Z u a) ⬝ᵥ envC η X Z u' a' = if u = u' ∧ a = a' then 1 else 0 := by
  rw [LCFamily1Aux.envC_inner_any, LCFamily1Aux.star_ofReal_sqrt_mul (sub_nonneg.mpr hη.2),
    LCFamily1Aux.star_ofReal_sqrt_mul hη.1, ← Complex.ofReal_add]
  simp

/-- The cross products at `A` (D11; LApp `cross_inner_A`; C28):
`⟨e_P(j, v) | e_C(u, a)⟩ = η X_{aj} conj(Z_{uv})`, with `X, Z` the visible blocks. -/
theorem inner_envP_envC {η : ℝ} (hη : 0 ≤ η) (X Z : U (TC.Dat k ⊕ κ)) (j v u a : TC.Dat k) :
    star (envP (κ := κ) η j v) ⬝ᵥ envC η X Z u a =
      (η : ℂ) * TC.block X a j * star (TC.block Z u v) := by
  change ∑ l : Lab1 k κ, star (envP η j v l) * envC η X Z u a l = _
  rw [Lab1.sum_univ]
  have hcore : ∑ x : TC.Dat k ⊕ κ, ∑ y : TC.Dat k ⊕ κ,
      star (envP (κ := κ) η j v (Lab1.core x y)) * envC η X Z u a (Lab1.core x y) =
      (η : ℂ) * TC.block X a j * star (TC.block Z u v) := by
    simp only [envP, envC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec, Pi.single_apply,
      reduceCtorEq, if_false, mul_zero, zero_add]
    rw [Finset.sum_eq_single (Sum.inl j)]
    · rw [Finset.sum_eq_single (Sum.inl v)]
      · simp only [true_and, if_true, mul_one, TC.block_apply]
        calc star (Real.sqrt η : ℂ) * ((Real.sqrt η : ℂ) *
              ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) (Sum.inl j) *
                star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) (Sum.inl v))))
            = (star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ)) *
              ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) (Sum.inl j) *
                star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) (Sum.inl v))) := by
              ring
          _ = (η : ℂ) * (X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl a) (Sum.inl j) *
              star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (Sum.inl u) (Sum.inl v)) := by
              rw [LCFamily1Aux.star_ofReal_sqrt_mul hη, mul_assoc]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hother : (∑ j₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
        star (envP (κ := κ) η j v (.tagP j₁ v₁)) * envC η X Z u a (.tagP j₁ v₁)) = 0 ∧
      (∑ u₁ : TC.Dat k, ∑ a₁ : TC.Dat k,
        star (envP (κ := κ) η j v (.tagC u₁ a₁)) * envC η X Z u a (.tagC u₁ a₁)) = 0 ∧
      (∑ u₁ : TC.Dat k, star (envP (κ := κ) η j v (.fail u₁)) * envC η X Z u a (.fail u₁)) = 0 ∧
      star (envP (κ := κ) η j v .idle) * envC η X Z u a .idle = 0 ∧
      star (envP (κ := κ) η j v .bot) * envC η X Z u a .bot = 0 ∧
      star (envP (κ := κ) η j v .unused) * envC η X Z u a .unused = 0 := by
    simp [envP, envC, coreVec]
  rw [hcore, hother.1, hother.2.1, hother.2.2.1, hother.2.2.2.1, hother.2.2.2.2.1,
    hother.2.2.2.2.2]
  ring

/-- The cross products at `B` (D11; LApp `cross_inner_B`):
`⟨e^B_P(i, u) | e^B_C(v, g)⟩ = η Y_{gi} conj(Z_{uv})`. -/
theorem inner_envP_envC_transpose {η : ℝ} (hη : 0 ≤ η) (Y Z : U (TC.Dat k ⊕ κ))
    (i u v g : TC.Dat k) :
    star (envP (κ := κ) η i u) ⬝ᵥ envCB η Y Z v g =
      (η : ℂ) * TC.block Y g i * star (TC.block Z u v) := by
  have h := inner_envP_envC hη Y (Matrix.UnitaryGroup.transpose Z) i u v g
  simpa only [envCB, TC.block_apply, Matrix.UnitaryGroup.transpose_coe, Matrix.transpose_apply]
    using h

end Env

/-! ### The box -/

section Box

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ}

/-- The regime-1 box (D11, LApp Def B.2) on `Fin D`, in Gram form, with return probability
`p`, overlap `η`, activation probability `r`, hidden unitaries `X̂, Ẑ` and terminal pair `T`
(see the module docstring for the branches).  Box `A` of the family is `r = 1`. -/
def box1 (S : TC.Sectors k D) (p η r : ℝ) (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k)) :
    TC.EnvBox (Fin D) (Br1 k) (Lab1 k κ) where
  B b := match b with
    | .out j v => ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
        S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1)
    | .ret u a => ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * Matrix.single a u 1)
    | .fail u => ((Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
        S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1)
    | .idle => (Real.sqrt (1 - r) : ℂ) • 1
    | .bot => (Real.sqrt r : ℂ) • S.pathProj .bot
    | .unused => (Real.sqrt r : ℂ) • S.unusedProj
  e b := match b with
    | .out j v => envP η j v
    | .ret u a => envC η X Z u a
    | .fail u => Pi.single (Lab1.fail u) 1
    | .idle => Pi.single Lab1.idle 1
    | .bot => Pi.single Lab1.bot 1
    | .unused => Pi.single Lab1.unused 1

namespace LCFamily1Aux

/-- Output-path partition for `box1` at `r = 1`: `idle` and `unused` are isolated; `fail` and
`bot` share path `⊥`. -/
def brOut {k : ℕ} : Br1 k → Option (Option TC.Path)
  | .out _ _ => some (some .one)
  | .ret _ _ => some (some .zero)
  | .fail _ => some (some .bot)
  | .bot => some (some .bot)
  | .idle => some none
  | .unused => none

/-- Isometry for `box1` at `r = 1` (the always active box). -/
theorem box1_iso_one {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ}
    (S : TC.Sectors k D) {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k)) :
    (box1 S p η 1 X Z T).isoᴴ * (box1 S p η 1 X Z T).iso = 1 := by
  have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsq : star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹ = (2 ^ k : ℂ)⁻¹ := by
    rw [star_inv_sqrt_mul (pow_nonneg zero_le_two k), Complex.ofReal_pow, Complex.ofReal_ofNat]
  refine TC.EnvBox.iso_isometry_of_paths (box1 S p η 1 X Z T) brOut ?_ ?_ ?_
  · intro b b' hne
    cases b <;> cases b'
    all_goals try exact absurd rfl hne
    all_goals
      simp only [box1, Real.sqrt_one, sub_self, Real.sqrt_zero, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
        TC.Sectors.conjTranspose_coreOp,
        TC.Sectors.conjTranspose_unusedProj, Matrix.conjTranspose_one,
        Matrix.conjTranspose_single, star_one, Matrix.smul_mul, Matrix.mul_smul,
        Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp,
        TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
        TC.Sectors.pathProj, TC.Sectors.coreOp_zero_left, single_mul_single_path,
        reduceCtorEq, if_false, smul_zero, Finset.sum_const_zero]
  · intro b b' heq
    rw [TC.EnvBox.gram_apply]
    cases b <;> cases b' <;> simp only [brOut, Option.some.injEq, reduceCtorEq] at heq
    · simpa [box1] using envP_orthonormal (κ := κ) hη _ _ _ _
    · simpa [box1] using envC_orthonormal hη X Z _ _ _ _
    · simp [box1, Pi.single_apply, eq_comm]
    · simp [box1]
    · simp [box1]
    · simp [box1]
    · simp [box1]
    · simp [box1]
  · have hout : ∀ j v : TC.Dat k,
        ((box1 S p η 1 X Z T).B (.out j v))ᴴ * (box1 S p η 1 X Z T).B (.out j v) =
          S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j (2 ^ k : ℂ)⁻¹) := by
      intro j v
      change (((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
            S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1))ᴴ *
          (((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
            S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1)) = _
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
        Matrix.conjTranspose_one, TC.Sectors.coreOp_mul_coreOp,
        Matrix.conjTranspose_single, star_one, mul_one,
        Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one,
        ← TC.Sectors.coreOp_smul_right, Matrix.smul_single, smul_eq_mul, mul_one]
    have hret : ∀ u a : TC.Dat k,
        ((box1 S p η 1 X Z T).B (.ret u a))ᴴ * (box1 S p η 1 X Z T).B (.ret u a) =
          (p : ℂ) • S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u (2 ^ k : ℂ)⁻¹) := by
      intro u a
      have hT : ∀ h : Fin 2,
          ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * Matrix.single a u 1)ᴴ *
            ((T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) * Matrix.single a u 1) =
            Matrix.single u u 1 := by
        intro h
        have hu : (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ)ᴴ *
            (T.get h : Matrix (TC.Dat k) (TC.Dat k) ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
        calc Matrix.single u a (1 : ℂ) * (T.get h : Matrix _ _ ℂ)ᴴ *
              ((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1)
            = Matrix.single u a (1 : ℂ) *
                ((T.get h : Matrix _ _ ℂ)ᴴ * (T.get h : Matrix _ _ ℂ)) *
                Matrix.single a u 1 := by simp only [Matrix.mul_assoc]
          _ = Matrix.single u u 1 := by
                rw [hu, Matrix.mul_one, Matrix.single_mul_single_same, mul_one]
      have hsc : star ((Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
          ((Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) = (p : ℂ) * (2 ^ k : ℂ)⁻¹ := by
        rw [star_mul']
        calc star (Real.sqrt p : ℂ) * star (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
              ((Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)
            = (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              (star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) := by ring
          _ = (p : ℂ) * (2 ^ k : ℂ)⁻¹ := by rw [star_ofReal_sqrt_mul hp.1, hsq]
      simp only [box1, Real.sqrt_one, Complex.ofReal_one, one_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul,
        Finset.sum_mul, Finset.mul_sum, TC.Sectors.conjTranspose_coreOp,
        Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one, single_mul_single_fin2, ← Finset.smul_sum,
        smul_smul, mul_comm ((Real.sqrt p : ℂ) * _), hsc]
      have hsum_h : ∑ h' : Fin 2, ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1)
            (if h = h' then Matrix.single h h' (1 : ℂ) else 0)
            (((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1)ᴴ *
              ((T.get h' : Matrix _ _ ℂ) * Matrix.single a u 1)) =
          S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
        rw [Finset.sum_comm]
        calc ∑ h : Fin 2, ∑ h' : Fin 2,
              S.coreOp (Matrix.single .one .one 1)
                (if h = h' then Matrix.single h h' (1 : ℂ) else 0)
                (((T.get h : Matrix _ _ ℂ) * Matrix.single a u 1)ᴴ *
                  ((T.get h' : Matrix _ _ ℂ) * Matrix.single a u 1))
            = ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                (Matrix.single u u 1) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_eq_single h]
              · rw [if_pos rfl, hT h]
              · intro h' _ hh'; simp [hh'.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
          _ = S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
              rw [← coreOp_sum_mid, Matrix.sum_single_one]
      rw [hsum_h, mul_smul, ← TC.Sectors.coreOp_smul_right, Matrix.smul_single, smul_eq_mul,
        mul_one]
    have hfail : ∀ u : TC.Dat k,
        ((box1 S p η 1 X Z T).B (.fail u))ᴴ * (box1 S p η 1 X Z T).B (.fail u) =
          ((1 - p : ℝ) : ℂ) • S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
      intro u
      simp only [box1, Real.sqrt_one, Complex.ofReal_one, one_mul, Matrix.conjTranspose_smul,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ofReal_sqrt_mul_star (sub_nonneg.mpr hp.2), TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    rw [Br1.sum_univ]
    simp only [hout, hret, hfail, ← Finset.smul_sum, ← coreOp_sum_right]
    rw [show (∑ j : TC.Dat k, ∑ _v : TC.Dat k, Matrix.single j j (2 ^ k : ℂ)⁻¹) = 1 by
          simp only [card_dat_smul_mat, Matrix.smul_single, smul_eq_mul, mul_inv_cancel₀ h2ne,
            Matrix.sum_single_one],
        Matrix.sum_single_one]
    have hidle : ((box1 S p η 1 X Z T).B .idle)ᴴ * (box1 S p η 1 X Z T).B .idle = 0 := by
      simp [box1]
    have hbot : ((box1 S p η 1 X Z T).B .bot)ᴴ * (box1 S p η 1 X Z T).B .bot = S.pathProj .bot := by
      simp [box1]
    have hun : ((box1 S p η 1 X Z T).B .unused)ᴴ * (box1 S p η 1 X Z T).B .unused =
        S.unusedProj := by
      simp [box1]
    rw [hidle, hbot, hun, add_zero]
    change S.pathProj .zero + (p : ℂ) • S.pathProj .one + ((1 - p : ℝ) : ℂ) • S.pathProj .one +
        S.pathProj .bot + S.unusedProj = 1
    have hp1 : (p : ℂ) • S.pathProj .one + ((1 - p : ℝ) : ℂ) • S.pathProj .one =
        S.pathProj .one := by
      rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    rw [add_assoc (S.pathProj .zero), hp1, ← S.pathProj_three_add_unusedProj]

end LCFamily1Aux

/-- **C25** (LApp [L1], `lowBoxA_complete`, `lowBoxB_complete`): for `p, η, r ∈ [0, 1]` and
every value of the hidden gates, the box is an isometry `ℂ^D → ℂ^D ⊗ ℂ^{Lab1}`. -/
theorem box1_iso (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (X Z : U (TC.Dat k ⊕ κ))
    (T : Pair (TC.Dat k)) : (box1 S p η r X Z T).isoᴴ * (box1 S p η r X Z T).iso = 1 := by
  let Xr := box1 S p η r X Z T
  let X1 := box1 S p η 1 X Z T
  have hB : ∀ b : Br1 k, b ≠ .idle → Xr.B b = (Real.sqrt r : ℂ) • X1.B b := by
    intro b hb
    cases b with
    | idle => exact absurd rfl hb
    | out j v =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul]
    | ret u a =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt p : ℂ) *
          (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul, mul_assoc]
    | fail u =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ)) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt (1 - p) : ℂ)) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul]
    | bot =>
      show (Real.sqrt r : ℂ) • _ = (Real.sqrt r : ℂ) • ((Real.sqrt 1 : ℂ) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
    | unused =>
      show (Real.sqrt r : ℂ) • _ = (Real.sqrt r : ℂ) • ((Real.sqrt 1 : ℂ) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
  have he : Xr.e = X1.e := rfl
  have hg_idle_l : ∀ b : Br1 k, Xr.gram .idle b = if b = .idle then 1 else 0 := by
    intro b
    cases b <;> simp [Xr, box1, envP, envC, coreVec]
  have hg_idle_r : ∀ b : Br1 k, Xr.gram b .idle = if b = .idle then 1 else 0 := by
    intro b
    cases b <;> simp [Xr, box1, envP, envC, coreVec]
  have h1 : ∑ b, ∑ b', X1.gram b b' • ((X1.B b)ᴴ * X1.B b') = 1 := by
    rw [← TC.EnvBox.conjTranspose_iso_mul_iso]
    exact LCFamily1Aux.box1_iso_one S hp hη X Z T
  have h1_er : ∑ b ∈ Finset.univ.erase Br1.idle, ∑ b' ∈ Finset.univ.erase Br1.idle,
      X1.gram b b' • ((X1.B b)ᴴ * X1.B b') = 1 := by
    rw [← h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Br1.idle)]
    have h0 : ∑ b', X1.gram .idle b' • ((X1.B .idle)ᴴ * X1.B b') = 0 := by
      simp [X1, box1]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Br1.idle)]
    have h0' : X1.gram b .idle • ((X1.B b)ᴴ * X1.B .idle) = 0 := by
      simp [X1, box1]
    rw [h0', zero_add]
  rw [TC.EnvBox.conjTranspose_iso_mul_iso,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Br1.idle)]
  have hidle : ∑ b', Xr.gram .idle b' • ((Xr.B .idle)ᴴ * Xr.B b') =
      ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Fintype.sum_eq_single Br1.idle]
    · rw [hg_idle_l, if_pos rfl, one_smul]
      show ((Real.sqrt (1 - r) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ *
          ((Real.sqrt (1 - r) : ℂ) • 1) = ((1 - r : ℝ) : ℂ) • 1
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, LCFamily1Aux.star_ofReal_sqrt_mul (sub_nonneg.mpr hr.2)]
    · intro b' hb'
      rw [hg_idle_l, if_neg hb', zero_smul]
  have hrest : ∑ b ∈ Finset.univ.erase Br1.idle, ∑ b', Xr.gram b b' • ((Xr.B b)ᴴ * Xr.B b') =
      (r : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [← h1_er, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Br1.idle), Finset.smul_sum]
    have h0 : Xr.gram b .idle • ((Xr.B b)ᴴ * Xr.B .idle) = 0 := by
      rw [hg_idle_r, if_neg (Finset.ne_of_mem_erase hb), zero_smul]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun b' hb' => ?_
    rw [hB b (Finset.ne_of_mem_erase hb), hB b' (Finset.ne_of_mem_erase hb'),
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      smul_smul, show Xr.gram b b' = X1.gram b b' from rfl]
    congr 1
    rw [mul_assoc, LCFamily1Aux.star_ofReal_sqrt_mul hr.1, mul_comm]
  rw [hidle, hrest, ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

/-- The isometry depends continuously on the hidden gates (LC §5.4 `Family`: `contA`,
`contB`). -/
theorem continuous_box1_iso (S : TC.Sectors k D) (p η r : ℝ) {Θ : Type*} [TopologicalSpace Θ]
    {X Z : Θ → U (TC.Dat k ⊕ κ)} {T : Θ → Pair (TC.Dat k)} (hX : Continuous X)
    (hZ : Continuous Z) (hT : Continuous T) :
    Continuous fun θ => (box1 S p η r (X θ) (Z θ) (T θ)).iso := by
  refine TC.EnvBox.continuous_iso (fun θ => box1 S p η r (X θ) (Z θ) (T θ)) ?_ ?_
  · intro b
    cases b with
    | out j v => exact continuous_const
    | ret u a =>
      simp only [box1]
      refine Continuous.smul continuous_const (continuous_finsetSum _ fun h _ => ?_)
      exact LCFamily1Aux.continuous_coreOp S _ _
        ((continuous_subtype_val.comp ((continuous_pair_get h).comp hT)).matrix_mul
          continuous_const)
    | fail u => exact continuous_const
    | idle => exact continuous_const
    | bot => exact continuous_const
    | unused => exact continuous_const
  · intro b l
    cases b with
    | out j v => exact continuous_const
    | ret u a =>
      cases l with
      | core x y =>
        simp only [box1, envC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coreVec,
          Pi.single_eq_of_ne (show Lab1.core x y ≠ Lab1.tagC u a by simp), mul_zero, zero_add]
        exact continuous_const.mul
          (((continuous_subtype_val.comp hX).matrix_elem (Sum.inl a) x).mul
            (((continuous_subtype_val.comp hZ).matrix_elem (Sum.inl u) y).star))
      | tagP j v =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
      | tagC u' a' =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
      | fail u' =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
      | idle =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
      | bot =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
      | unused =>
        simp only [box1, envC, coreVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact continuous_const
    | fail u => exact continuous_const
    | idle => exact continuous_const
    | bot => exact continuous_const
    | unused => exact continuous_const

variable (S : TC.Sectors k D) (p η r : ℝ) (X Z : U (TC.Dat k ⊕ κ)) (T : Pair (TC.Dat k))

/-- The tagged outward Kraus operator (C28): `K_{tagP j v} = √(1-η) B_{out j v}`. -/
theorem kraus_box1_tagP (j v : TC.Dat k) :
    (box1 S p η r X Z T).kraus (.tagP j v) =
      (Real.sqrt (1 - η) : ℂ) • (box1 S p η r X Z T).B (.out j v) := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  have hout : ∑ j' : TC.Dat k, ∑ v' : TC.Dat k,
      (box1 S p η r X Z T).e (.out j' v') (.tagP j v) • (box1 S p η r X Z T).B (.out j' v') =
      (Real.sqrt (1 - η) : ℂ) • (box1 S p η r X Z T).B (.out j v) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single v]
      · simp [box1, envP, coreVec]
      · intro v' _ hv'; simp [box1, envP, coreVec, hv'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun v' _ => by
        simp [box1, envP, coreVec, hj'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hout]
  simp [box1, envC, coreVec]

/-- The tagged return Kraus operator (C28): `K_{tagC u a} = √(1-η) B_{ret u a}`. -/
theorem kraus_box1_tagC (u a : TC.Dat k) :
    (box1 S p η r X Z T).kraus (.tagC u a) =
      (Real.sqrt (1 - η) : ℂ) • (box1 S p η r X Z T).B (.ret u a) := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  have hret : ∑ u' : TC.Dat k, ∑ a' : TC.Dat k,
      (box1 S p η r X Z T).e (.ret u' a') (.tagC u a) • (box1 S p η r X Z T).B (.ret u' a') =
      (Real.sqrt (1 - η) : ℂ) • (box1 S p η r X Z T).B (.ret u a) := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single a]
      · simp [box1, envC, coreVec]
      · intro a' _ ha'; simp [box1, envC, coreVec, ha'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun a' _ => by
        simp [box1, envC, coreVec, hu'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hret]
  simp [box1, envP, coreVec]

/-- The untagged Kraus operators: `K_{core x y} = √η (∑_{j,v} [x = j, y = v] B_{out j v} +
∑_{u,a} X̂_{a x} conj(Ẑ_{u y}) B_{ret u a})`. -/
theorem kraus_box1_core (x y : TC.Dat k ⊕ κ) :
    (box1 S p η r X Z T).kraus (.core x y) =
      (Real.sqrt η : ℂ) •
        ((∑ j, ∑ v, (if x = .inl j ∧ y = .inl v then (1 : ℂ) else 0) •
            (box1 S p η r X Z T).B (.out j v)) +
          ∑ u, ∑ a, ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
              star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)) •
            (box1 S p η r X Z T).B (.ret u a)) := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  have hout : ∀ j v : TC.Dat k,
      (box1 S p η r X Z T).e (.out j v) (.core x y) • (box1 S p η r X Z T).B (.out j v) =
        (Real.sqrt η : ℂ) • ((if x = .inl j ∧ y = .inl v then (1 : ℂ) else 0) •
          (box1 S p η r X Z T).B (.out j v)) := by
    intro j v
    rw [smul_smul]
    congr 1
    simp [box1, envP, coreVec]
  have hret : ∀ u a : TC.Dat k,
      (box1 S p η r X Z T).e (.ret u a) (.core x y) • (box1 S p η r X Z T).B (.ret u a) =
        (Real.sqrt η : ℂ) • (((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
            star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)) •
          (box1 S p η r X Z T).B (.ret u a)) := by
    intro u a
    rw [smul_smul]
    congr 1
    simp [box1, envC, coreVec]
  have hrest : (∑ u : TC.Dat k,
        (box1 S p η r X Z T).e (.fail u) (.core x y) • (box1 S p η r X Z T).B (.fail u)) +
      ((box1 S p η r X Z T).e .idle (.core x y) • (box1 S p η r X Z T).B .idle +
      ((box1 S p η r X Z T).e .bot (.core x y) • (box1 S p η r X Z T).B .bot +
      (box1 S p η r X Z T).e .unused (.core x y) • (box1 S p η r X Z T).B .unused)) = 0 := by
    simp [box1]
  simp only [hout, hret, add_assoc]
  rw [hrest, add_zero]
  simp_rw [← Finset.smul_sum]
  rw [← smul_add]

/-- The Kraus operator of a failed return. -/
theorem kraus_box1_fail (u : TC.Dat k) :
    (box1 S p η r X Z T).kraus (.fail u) = (box1 S p η r X Z T).B (.fail u) := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  have hf : ∑ u' : TC.Dat k,
      (box1 S p η r X Z T).e (.fail u') (.fail u) • (box1 S p η r X Z T).B (.fail u') =
      (box1 S p η r X Z T).B (.fail u) := by
    rw [Finset.sum_eq_single u]
    · simp [box1]
    · intro u' _ hu'; simp [box1, hu'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hf]
  simp [box1, envP, envC, coreVec]

/-- An inactive call: `K_idle = √(1-r) 1` ([S4]). -/
theorem kraus_box1_idle :
    (box1 S p η r X Z T).kraus .idle = (Real.sqrt (1 - r) : ℂ) • 1 := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  simp [box1, envP, envC, coreVec]

/-- The label `bot`: `K_bot = √r Π_⊥` (FL-5). -/
theorem kraus_box1_bot :
    (box1 S p η r X Z T).kraus .bot = (Real.sqrt r : ℂ) • S.pathProj .bot := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  simp [box1, envP, envC, coreVec]

/-- The label `unused`: `K_unused = √r P_unused` (FL-5). -/
theorem kraus_box1_unused :
    (box1 S p η r X Z T).kraus .unused = (Real.sqrt r : ℂ) • S.unusedProj := by
  rw [TC.EnvBox.kraus_apply, Br1.sum_univ]
  simp [box1, envP, envC, coreVec]

/-- **Activation** ([S4]): on every label but `idle`, the Kraus operator of the box with
activation probability `r` is `√r` times that of the always active box (`r = 1`). -/
theorem kraus_box1_of_ne_idle {l : Lab1 k κ} (hl : l ≠ .idle) :
    (box1 S p η r X Z T).kraus l = (Real.sqrt r : ℂ) • (box1 S p η 1 X Z T).kraus l := by
  have hB : ∀ b : Br1 k, b ≠ .idle →
      (box1 S p η r X Z T).B b = (Real.sqrt r : ℂ) • (box1 S p η 1 X Z T).B b := by
    intro b hb
    cases b with
    | idle => exact absurd rfl hb
    | out j v =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul]
    | ret u a =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt p : ℂ) *
          (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul, mul_assoc]
    | fail u =>
      show ((Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ)) • _ =
        (Real.sqrt r : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt (1 - p) : ℂ)) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul]
    | bot =>
      show (Real.sqrt r : ℂ) • _ = (Real.sqrt r : ℂ) • ((Real.sqrt 1 : ℂ) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
    | unused =>
      show (Real.sqrt r : ℂ) • _ = (Real.sqrt r : ℂ) • ((Real.sqrt 1 : ℂ) • _)
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [TC.EnvBox.kraus_apply, TC.EnvBox.kraus_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = .idle
  · subst hb
    simp [box1, Pi.single_eq_of_ne hl]
  · rw [hB b hb, smul_comm]
    rfl

/-- **FL-5 on `⊥`**: on inputs already on `⊥` the box is the identity, with the label `bot`
(amplitude `√r`) or `idle` (amplitude `√(1-r)`), whatever `p, η, X̂, Ẑ, T`. -/
theorem kraus_box1_mul_pathProj_bot (l : Lab1 k κ) :
    (box1 S p η r X Z T).kraus l * S.pathProj .bot =
      (if l = .bot then (Real.sqrt r : ℂ) else if l = .idle then (Real.sqrt (1 - r) : ℂ) else 0) •
        S.pathProj .bot := by
  have hB_out : ∀ j v, (box1 S p η r X Z T).B (.out j v) * S.pathProj .bot = 0 := by
    intro j v
    simp [box1, TC.Sectors.pathProj]
  have hB_ret : ∀ u a, (box1 S p η r X Z T).B (.ret u a) * S.pathProj .bot = 0 := by
    intro u a
    simp [box1, TC.Sectors.pathProj, add_mul]
  have hB_fail : ∀ u, (box1 S p η r X Z T).B (.fail u) * S.pathProj .bot = 0 := by
    intro u
    simp [box1, TC.Sectors.pathProj]
  cases l with
  | tagP j v => simp [kraus_box1_tagP, hB_out]
  | tagC u a => simp [kraus_box1_tagC, hB_ret]
  | core x y => simp [kraus_box1_core, add_mul, Finset.sum_mul, hB_out, hB_ret]
  | fail u => simp [kraus_box1_fail, hB_fail]
  | idle => simp [kraus_box1_idle]
  | bot => simp [kraus_box1_bot]
  | unused => simp [kraus_box1_unused]

/-- **FL-5 on the unused levels**: there the box is the identity, with the label `unused`
(amplitude `√r`) or `idle` (amplitude `√(1-r)`), whatever `p, η, X̂, Ẑ, T`. -/
theorem kraus_box1_mul_unusedProj (l : Lab1 k κ) :
    (box1 S p η r X Z T).kraus l * S.unusedProj =
      (if l = .unused then (Real.sqrt r : ℂ) else if l = .idle then (Real.sqrt (1 - r) : ℂ)
        else 0) • S.unusedProj := by
  have hB_out : ∀ j v, (box1 S p η r X Z T).B (.out j v) * S.unusedProj = 0 := by
    intro j v; simp [box1]
  have hB_ret : ∀ u a, (box1 S p η r X Z T).B (.ret u a) * S.unusedProj = 0 := by
    intro u a; simp [box1, add_mul]
  have hB_fail : ∀ u, (box1 S p η r X Z T).B (.fail u) * S.unusedProj = 0 := by
    intro u; simp [box1]
  cases l with
  | tagP j v => simp [kraus_box1_tagP, hB_out]
  | tagC u a => simp [kraus_box1_tagC, hB_ret]
  | core x y => simp [kraus_box1_core, add_mul, Finset.sum_mul, hB_out, hB_ret]
  | fail u => simp [kraus_box1_fail, hB_fail]
  | idle => simp [kraus_box1_idle]
  | bot => simp [kraus_box1_bot]
  | unused => simp [kraus_box1_unused]

end Box

end

end Indefinite.LC
