import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# PBT track 1: the group algebra `ℂ[S_k]` and the Jucys–Murphy elements

**Paper.** Appendix C (`locations.tex`), subsection `app:port`, inequality `eq:portbound`: the
port-based-teleportation spectrum, cited there from Christandl et al. (CMP 2021, Lemmas 3.6–3.7),
and the "content rule" used again in Appendix D (`weights.tex`, after `eq:transfer`). The paper's
argument: `h(V†V − I)` on the one-hole space sums the transpositions that move the missing
position, i.e. it is the difference of the transposition sums on all `k` sites and on the
remaining `k − 1` sites; on each Young diagram such a sum acts by the total content, and branching
adds one box, so the difference acts by the content of the added box.

**Plan.** Tier C outline Part 5.11 (first module of the PBT track, which re-plans the
`LAppYoung*` track of lower-bound appendix outline §5.1 along the Okounkov–Vershik route) and Part 6,
external results X1 (one-sided bound, for Lemma 9) and X2 (two-sided bound, for the fixed-error
track); lower-bound appendix outline Part 3, item E1. The track ends by proving LApp's
`ContentBound`.

**Contents.**
* `PermAlg k = MonoidAlgebra ℂ (Equiv.Perm (Fin k))`, the basis map `ofPerm`, the transpositions
  `transp i j`, and an induction principle along the basis.
* The Jucys–Murphy elements `jm i = Σ_{j < i} (j i)`: `jm 0 = 0`, a permutation fixing `i` and
  preserving `{j < i}` commutes with `jm i` (`commute_ofPerm_jm`; in particular `jm i` centralises
  `S_i`, `commute_ofPerm_jm_of_ge`), and the `jm i` commute pairwise (`jm_commute`).
* The transposition sum `transpSum k = Σ_i jm i = Σ_{j < i} (j i)` (the paper's `C_k`) is central
  (`transpSum_commute`).
* `S_k ⊂ S_{k+1}`: `castPerm` extends a permutation by fixing `Fin.last k`; `castAlg` is the
  induced algebra map; the image of `castPerm` is the stabiliser of `Fin.last k`, with the coset
  decomposition `τ = (τ(last), last) · castPerm σ`; `castAlg` maps `jm i` to `jm i.castSucc`;
  the new element `jm (Fin.last k)` commutes with `castAlg ℂ[S_k]`; and
  `transpSum (k + 1) = castAlg (transpSum k) + jm (Fin.last k)` (`C_{k+1} = C_k + X_{k+1}`).

**Conventions.** Indices are 0-based: the paper's `X_1, …, X_k` are `jm 0, …, jm (k − 1)`, so
`jm 0 = 0` and the paper's `X_{i+1}` is `jm i`. `S_k` sits in `S_{k+1}` as the permutations fixing
`Fin.last k` (positions `Fin.castSucc j`), so `S_1 ⊂ S_2 ⊂ ⋯` is the Gelfand–Tsetlin chain whose
successive Jucys–Murphy elements are the `jm i`. A transposition with equal entries is `1`
(`transp_self`).

**Consumers.** `PBTPermRep` (representations through `MonoidAlgebra.lift`, see `lift_ofPerm`;
Hermitian commuting JM operators, `jm_commute`) and `PBTCoxeter` (`s_i X_i s_i = X_{i+1} − s_i`
from `transp_conj`; `[s_i, X_j] = 0` from `commute_transp_jm`); later `PBTInduced` (right
multiplication by `X_k` on the induced module, `commute_castPerm_jm_last`, `transpSum_succ`, the
coset lemmas) and `PBTOneHole` (`jm_last`).
-/

namespace Indefinite
namespace PBT

open Finset

noncomputable section

/-! ### The group algebra `ℂ[S_k]` -/

/-- The group algebra `ℂ[S_k]` of the symmetric group on `Fin k`. -/
abbrev PermAlg (k : ℕ) : Type := MonoidAlgebra ℂ (Equiv.Perm (Fin k))

variable {k : ℕ}

/-- The basis element of a permutation, as a monoid homomorphism `S_k →* ℂ[S_k]`. -/
def ofPerm : Equiv.Perm (Fin k) →* PermAlg k := MonoidAlgebra.of ℂ (Equiv.Perm (Fin k))

theorem ofPerm_apply (σ : Equiv.Perm (Fin k)) : ofPerm σ = MonoidAlgebra.single σ (1 : ℂ) :=
  rfl

theorem ofPerm_injective : Function.Injective (ofPerm (k := k)) :=
  MonoidAlgebra.of_injective

/-- An algebra map out of `ℂ[S_k]` built from a monoid map (e.g. a representation), on a basis
element. -/
theorem lift_ofPerm {A : Type*} [Semiring A] [Algebra ℂ A] (F : Equiv.Perm (Fin k) →* A)
    (σ : Equiv.Perm (Fin k)) :
    MonoidAlgebra.lift ℂ A (Equiv.Perm (Fin k)) F (ofPerm σ) = F σ :=
  MonoidAlgebra.lift_of F σ

/-- Induction on `ℂ[S_k]` along the basis `ofPerm σ`. -/
@[elab_as_elim]
theorem induction_ofPerm {p : PermAlg k → Prop} (x : PermAlg k) (hσ : ∀ σ, p (ofPerm σ))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x)) : p x :=
  MonoidAlgebra.induction_on x hσ hadd hsmul

/-- Algebra maps out of `ℂ[S_k]` that agree on the basis are equal. -/
theorem algHom_ext_ofPerm {A : Type*} [Semiring A] [Algebra ℂ A] {φ ψ : PermAlg k →ₐ[ℂ] A}
    (h : ∀ σ, φ (ofPerm σ) = ψ (ofPerm σ)) : φ = ψ :=
  MonoidAlgebra.algHom_ext h

/-- An element commuting with every basis element commutes with everything. -/
theorem commute_of_commute_ofPerm {a : PermAlg k} (h : ∀ σ, Commute a (ofPerm σ))
    (x : PermAlg k) : Commute a x :=
  induction_ofPerm x h (fun _ _ hx hy => hx.add_right hy) fun c _ hx => hx.smul_right c

/-! ### Transpositions -/

/-- The transposition `(i j) ∈ ℂ[S_k]`; it is `1` when `i = j` (`transp_self`). -/
def transp (i j : Fin k) : PermAlg k := ofPerm (Equiv.swap i j)

theorem transp_comm (i j : Fin k) : transp i j = transp j i := by
  rw [transp, transp, Equiv.swap_comm]

@[simp] theorem transp_self (i : Fin k) : transp i i = 1 := by
  rw [transp, Equiv.swap_self]
  exact map_one ofPerm

@[simp] theorem transp_mul_self (i j : Fin k) : transp i j * transp i j = 1 := by
  rw [transp, ← map_mul, Equiv.swap_mul_self, map_one]

/-- Moving a permutation past a transposition: `σ · (i j) = (σ i, σ j) · σ`. -/
theorem ofPerm_mul_transp (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    ofPerm σ * transp i j = transp (σ i) (σ j) * ofPerm σ := by
  rw [transp, transp, ← map_mul, ← map_mul, Equiv.swap_apply_apply, inv_mul_cancel_right]

/-- Conjugating a transposition by a transposition `s = (a b)`:
`(a b)(i j)(a b) = (s i, s j)`. -/
theorem transp_conj (a b i j : Fin k) :
    transp a b * transp i j * transp a b =
      transp (Equiv.swap a b i) (Equiv.swap a b j) := by
  have h : transp a b * transp i j =
      transp (Equiv.swap a b i) (Equiv.swap a b j) * transp a b :=
    ofPerm_mul_transp (Equiv.swap a b) i j
  rw [h, mul_assoc, transp_mul_self, mul_one]

/-! ### Jucys–Murphy elements -/

/-- The Jucys–Murphy element `X_i = Σ_{j < i} (j i)`. Indices are 0-based: `jm 0 = 0` and the
paper's `X_{i+1}` is `jm i`. -/
def jm (i : Fin k) : PermAlg k := ∑ j ∈ Iio i, transp j i

/-- `X_1 = 0` (0-based: `jm 0 = 0`). -/
@[simp] theorem jm_zero (k : ℕ) : jm (0 : Fin (k + 1)) = 0 :=
  Finset.sum_eq_zero fun j hj => absurd (Finset.mem_Iio.mp hj) (Fin.not_lt_zero j)

/-- A permutation that fixes `i` and maps `{j | j < i}` into itself commutes with `X_i`. This
covers every permutation of `{0, …, i − 1}` (so `X_i` centralises `ℂ[S_i]`) and every permutation
of `{i + 1, …, k − 1}`. -/
theorem commute_ofPerm_jm {σ : Equiv.Perm (Fin k)} {i : Fin k} (hi : σ i = i)
    (hlt : ∀ j, j < i → σ j < i) : Commute (ofPerm σ) (jm i) := by
  -- `σ` maps the finite set `{j < i}` injectively into itself, hence onto itself
  have hmap : (Iio i).map σ.toEmbedding = Iio i :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_Iio.mpr (hlt a (Finset.mem_Iio.mp ha)))
      (Finset.card_map _).ge
  unfold Commute SemiconjBy
  rw [jm, Finset.mul_sum, Finset.sum_mul]
  calc ∑ j ∈ Iio i, ofPerm σ * transp j i
      = ∑ j ∈ Iio i, transp (σ j) i * ofPerm σ :=
        Finset.sum_congr rfl fun j _ => by rw [ofPerm_mul_transp, hi]
    _ = ∑ j ∈ (Iio i).map σ.toEmbedding, transp j i * ofPerm σ :=
        (Finset.sum_map (Iio i) σ.toEmbedding fun j => transp j i * ofPerm σ).symm
    _ = ∑ j ∈ Iio i, transp j i * ofPerm σ := by rw [hmap]

/-- `X_i` centralises `S_i`: a permutation fixing every site `j ≥ i` commutes with `X_i`. -/
theorem commute_ofPerm_jm_of_ge {σ : Equiv.Perm (Fin k)} {i : Fin k}
    (h : ∀ j, i ≤ j → σ j = j) : Commute (ofPerm σ) (jm i) := by
  refine commute_ofPerm_jm (h i le_rfl) fun j hj => ?_
  by_contra hcon
  rw [σ.injective (h (σ j) (not_lt.mp hcon))] at hcon
  exact hcon hj

/-- A permutation fixing every site `j ≤ i` commutes with `X_i`. -/
theorem commute_ofPerm_jm_of_le {σ : Equiv.Perm (Fin k)} {i : Fin k}
    (h : ∀ j, j ≤ i → σ j = j) : Commute (ofPerm σ) (jm i) :=
  commute_ofPerm_jm (h i le_rfl) fun j hj => by rw [h j hj.le]; exact hj

/-- A transposition of two sites that lie on the same side of `i` (and differ from `i`) commutes
with `X_i`. For adjacent transpositions this is `[s_m, X_i] = 0` for `m ∉ {i − 1, i}`. -/
theorem commute_transp_jm {a b i : Fin k} (ha : a ≠ i) (hb : b ≠ i) (hab : a < i ↔ b < i) :
    Commute (transp a b) (jm i) := by
  refine commute_ofPerm_jm (Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm) fun j hj => ?_
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · exact hab.mp (h₁ ▸ hj)
  · exact hab.mpr (h₂ ▸ hj)
  · exact hj

/-- For `j < i`, every transposition `(l j)` with `l < j` lies on one side of `i`, so `X_j`
commutes with `X_i`. -/
private theorem jm_commute_of_lt {i j : Fin k} (h : j < i) : Commute (jm j) (jm i) := by
  show Commute (∑ l ∈ Iio j, transp l j) (jm i)
  refine Commute.sum_left _ _ _ fun l hl => ?_
  have hl' : l < j := Finset.mem_Iio.mp hl
  exact commute_transp_jm (hl'.trans h).ne h.ne (iff_of_true (hl'.trans h) h)

/-- The Jucys–Murphy elements commute pairwise. -/
theorem jm_commute (i j : Fin k) : Commute (jm i) (jm j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact jm_commute_of_lt h
  · exact Commute.refl _
  · exact (jm_commute_of_lt h).symm

/-! ### The transposition sum -/

/-- The class sum of transpositions `C_k = Σ_i X_i = Σ_{j < i} (j i)`. -/
def transpSum (k : ℕ) : PermAlg k := ∑ i : Fin k, jm i

/-- Splitting a row sum `Σ_j (i j)` at `j < i`, `j = i`, `j > i`. -/
private theorem sum_transp_split (i : Fin k) :
    ∑ j : Fin k, transp i j = jm i + (1 + ∑ j ∈ Ioi i, transp i j) := by
  have hU : (Iio i ∪ Ici i : Finset (Fin k)) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge j i
  have hD : Disjoint (Iio i) (Ici i) :=
    Finset.disjoint_left.mpr fun j hj hj' =>
      absurd (Finset.mem_Ici.mp hj') (not_le.mpr (Finset.mem_Iio.mp hj))
  rw [← hU, Finset.sum_union hD, Finset.Ici_eq_cons_Ioi, Finset.sum_cons, transp_self, jm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => transp_comm i j

/-- The strictly upper triangle `Σ_{i < j} (i j)` is again `C_k`. -/
private theorem sum_sum_Ioi_transp (k : ℕ) :
    ∑ i : Fin k, ∑ j ∈ Ioi i, transp i j = transpSum k := by
  have h : ∑ i : Fin k, ∑ j ∈ Ioi i, transp i j = ∑ j : Fin k, ∑ i ∈ Iio j, transp i j :=
    Finset.sum_comm' fun x y => by simp
  exact h

/-- `Σ_{i,j} (i j) = 2 C_k + k·1`: the off-diagonal terms count every transposition twice and the
diagonal terms are `transp i i = 1`. -/
theorem sum_sum_transp (k : ℕ) :
    ∑ i : Fin k, ∑ j : Fin k, transp i j = (2 : ℂ) • transpSum k + (k : ℂ) • (1 : PermAlg k) := by
  have hT : ∑ i : Fin k, jm i = transpSum k := rfl
  have hone : ∑ _i : Fin k, (1 : PermAlg k) = (k : ℂ) • (1 : PermAlg k) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ]
  simp only [sum_transp_split, Finset.sum_add_distrib]
  rw [hT, hone, sum_sum_Ioi_transp, two_smul ℂ]
  abel

/-- The full double sum `Σ_{i,j} (i j)` commutes with every permutation: conjugation by `σ`
permutes its terms. -/
private theorem commute_ofPerm_sum_sum_transp (σ : Equiv.Perm (Fin k)) :
    Commute (ofPerm σ) (∑ i : Fin k, ∑ j : Fin k, transp i j) := by
  unfold Commute SemiconjBy
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ofPerm_mul_transp]
  exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl

/-- The transposition sum `C_k` is central in `ℂ[S_k]`. -/
theorem transpSum_commute (k : ℕ) (x : PermAlg k) : Commute (transpSum k) x := by
  refine commute_of_commute_ofPerm (fun σ => ?_) x
  have h1 : Commute (ofPerm σ) ((2 : ℂ) • transpSum k + (k : ℂ) • (1 : PermAlg k)) := by
    rw [← sum_sum_transp]
    exact commute_ofPerm_sum_sum_transp σ
  have h2 : Commute (ofPerm σ) ((2 : ℂ) • transpSum k) := by
    have := h1.sub_right ((Commute.one_right (ofPerm σ)).smul_right (k : ℂ))
    rwa [add_sub_cancel_right] at this
  have h3 : Commute (ofPerm σ) (transpSum k) := by
    have := h2.smul_right (1 / 2 : ℂ)
    rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
  exact h3.symm

theorem transpSum_mem_center (k : ℕ) : transpSum k ∈ Subalgebra.center ℂ (PermAlg k) :=
  Subalgebra.mem_center_iff.mpr fun x => (transpSum_commute k x).eq.symm

/-! ### `S_k ⊂ S_{k+1}` -/

/-- `S_k ⊂ S_{k+1}`: a permutation of `Fin k` extended to `Fin (k + 1)` by fixing
`Fin.last k`. -/
def castPerm : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) :=
  Equiv.Perm.extendDomainHom (finSuccAboveEquiv (Fin.last k))

@[simp] theorem castPerm_castSucc (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    castPerm σ j.castSucc = (σ j).castSucc := by
  simpa [castPerm, finSuccAboveEquiv_apply, Fin.succAbove_last] using
    Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv (Fin.last k)) j

@[simp] theorem castPerm_last (σ : Equiv.Perm (Fin k)) :
    castPerm σ (Fin.last k) = Fin.last k :=
  Equiv.Perm.extendDomain_apply_not_subtype σ _ (by simp)

theorem castPerm_injective : Function.Injective (castPerm (k := k)) :=
  Equiv.Perm.extendDomainHom_injective _

theorem castPerm_swap (i j : Fin k) :
    castPerm (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  ext x
  induction x using Fin.lastCases with
  | last =>
    rw [castPerm_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
      (Fin.castSucc_lt_last j).ne']
  | cast y => rw [castPerm_castSucc, (Fin.castSucc_injective k).swap_apply]

/-- The image of `castPerm` is the stabiliser of `Fin.last k`. -/
theorem exists_castPerm_iff (τ : Equiv.Perm (Fin (k + 1))) :
    (∃ σ, castPerm σ = τ) ↔ τ (Fin.last k) = Fin.last k := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact castPerm_last σ
  · intro h
    -- a permutation fixing `last` maps every `castSucc j` to a non-`last` site
    have hne : ∀ π : Equiv.Perm (Fin (k + 1)), π (Fin.last k) = Fin.last k →
        ∀ j : Fin k, π j.castSucc ≠ Fin.last k := by
      intro π hπ j hj
      rw [← hπ] at hj
      exact (Fin.castSucc_lt_last j).ne (π.injective hj)
    have h' : τ⁻¹ (Fin.last k) = Fin.last k := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact h.symm
    refine ⟨⟨fun j => (τ j.castSucc).castPred (hne τ h j),
      fun j => (τ⁻¹ j.castSucc).castPred (hne τ⁻¹ h' j), fun j => by simp, fun j => by simp⟩,
      Equiv.ext fun x => ?_⟩
    induction x using Fin.lastCases with
    | last => rw [castPerm_last, h]
    | cast y =>
      rw [castPerm_castSucc]
      exact Fin.castSucc_castPred _ (hne τ h y)

/-- Coset decomposition `S_{k+1} = ⋃_a (a, last) · S_k`: every `τ` is
`(τ(last), last) · castPerm σ`. -/
theorem exists_swap_mul_castPerm (τ : Equiv.Perm (Fin (k + 1))) :
    ∃ σ, τ = Equiv.swap (τ (Fin.last k)) (Fin.last k) * castPerm σ := by
  obtain ⟨σ, hσ⟩ := (exists_castPerm_iff
    (Equiv.swap (τ (Fin.last k)) (Fin.last k) * τ)).mpr (by simp)
  exact ⟨σ, by rw [hσ, Equiv.swap_mul_self_mul]⟩

/-- Uniqueness in the coset decomposition. -/
theorem swap_mul_castPerm_inj {a b : Fin (k + 1)} {σ σ' : Equiv.Perm (Fin k)}
    (h : Equiv.swap a (Fin.last k) * castPerm σ = Equiv.swap b (Fin.last k) * castPerm σ') :
    a = b ∧ σ = σ' := by
  have hab : a = b := by
    simpa using congrArg (fun τ : Equiv.Perm (Fin (k + 1)) => τ (Fin.last k)) h
  subst hab
  exact ⟨rfl, castPerm_injective (mul_left_cancel h)⟩

/-- `ℂ[S_k] → ℂ[S_{k+1}]`, the algebra map induced by `castPerm`. -/
def castAlg : PermAlg k →ₐ[ℂ] PermAlg (k + 1) := MonoidAlgebra.mapDomainAlgHom ℂ ℂ castPerm

@[simp] theorem castAlg_ofPerm (σ : Equiv.Perm (Fin k)) :
    castAlg (ofPerm σ) = ofPerm (castPerm σ) := by
  simp [castAlg, ofPerm_apply]

theorem castAlg_injective : Function.Injective (castAlg (k := k)) :=
  fun _ _ h => MonoidAlgebra.mapDomain_injective castPerm_injective h

@[simp] theorem castAlg_transp (i j : Fin k) :
    castAlg (transp i j) = transp i.castSucc j.castSucc := by
  simp only [transp, castAlg_ofPerm, castPerm_swap]

@[simp] theorem castAlg_jm (i : Fin k) : castAlg (jm i) = jm i.castSucc := by
  simp only [jm, map_sum, castAlg_transp]
  rw [Fin.Iio_castSucc, Finset.sum_map]
  rfl

/-- The new Jucys–Murphy element `X_{k+1} = Σ_{j ≤ k} (j, k+1)`, i.e. the sum of the
transpositions that move the last site. -/
theorem jm_last (k : ℕ) : jm (Fin.last k) = ∑ j : Fin k, transp j.castSucc (Fin.last k) := by
  rw [jm, Fin.Iio_last_eq_map, Finset.sum_map]
  rfl

/-- `C_{k+1} = C_k + X_{k+1}`. -/
theorem transpSum_succ (k : ℕ) :
    transpSum (k + 1) = castAlg (transpSum k) + jm (Fin.last k) := by
  simp only [transpSum, Fin.sum_univ_castSucc, map_sum, castAlg_jm]

/-- `X_{k+1}` commutes with `S_k`. -/
theorem commute_castPerm_jm_last (σ : Equiv.Perm (Fin k)) :
    Commute (ofPerm (castPerm σ)) (jm (Fin.last k)) := by
  refine commute_ofPerm_jm (castPerm_last σ) fun j hj => ?_
  obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hj)
  rw [castPerm_castSucc]
  exact Fin.castSucc_lt_last _

/-- `X_{k+1}` commutes with `ℂ[S_k] ⊂ ℂ[S_{k+1}]`; hence right multiplication by `X_{k+1}` is
well defined on modules induced from `S_k`. -/
theorem commute_castAlg_jm_last (x : PermAlg k) : Commute (castAlg x) (jm (Fin.last k)) := by
  induction x using induction_ofPerm with
  | hσ σ => rw [castAlg_ofPerm]; exact commute_castPerm_jm_last σ
  | hadd x y hx hy => rw [map_add]; exact hx.add_left hy
  | hsmul c x hx => rw [map_smul]; exact hx.smul_left c

end

end PBT
end Indefinite
