import Indefinite.UBOneAA
import Indefinite.UBProjection

/-!
# The one-`A` circuit (`UBOneA`)

Upper-bound track, wave 3; first end-to-end error bound.  The register wrappers, stage matrices,
isometry proofs, known channels (`oneAEnc`, `oneAMid`, `oneADec`, `oneACircuitChannel`), Kraus
family (`oneAKfull`, `oneAK0`, `oneAK1`), `oneA_map` and `oneA_ctrl` live in `UBOneAA` (imported
here; consumers import this file only).

**Paper.**  Section 4.1 (`sections/ports.tex`, `sec:late-input`, "What is lost when the input
arrives late?") and Section 4.4 (`sec:budgets`, proof of Theorem 6 `thm:separate`): with `N`
parallel calls to `B` and one call to `A`, run the exact port decoder for `B` on `|1⟩` and the
late decoder on `|0⟩`, obtaining error `O(a_B²)` with `a_B = d²/N`.  In Theorem 6 this handles
the small-`A` regime `M_A < 2d²` (where `min{1, d²/M_A} ≥ 1/2`), and in the introduction
(`sections/intro.tex`, §1.2) taking `N = ⌈d² √(25/(3ε))⌉` gives error `≤ ε` with `O(d²/√ε)`
calls.

**Plan.**  Tier C outline, Part 5.5, row `UBOneA` ("one-A circuit, error
`≤ (25/3)(d²/N)²` (FLAG-10); first end-to-end target"; imports `UBRegisters`, `UBMoments`,
`UBProjection`) and resolution R27 (`OneAData` lives in `UBBatchSlots`).  Source plan
upper-bound outline: deviation D-a (use the correlated middle program of `UBMoments` instead
of optimal PBT and `[li2026v1]`, FLAG-10), §1.2 (L8, L9), §1.4 (table: `‖1 − E_B √G_B‖ ≤
(25/6)a_B²`, one-`A` error `≤ (25/3)a_B²`), §2.10 ("The one-`A` circuit"), and §5.2 module 28.

## Deviations from the UB plan (module 28)

1. Resolution R27 moved `OneAData` and `oneAChannel` to `UBBatchSlots`, which this module does
   not import (only `UBRegisters`, `UBMoments`, `UBProjection`).  This file exports the three
   known channels `oneAEnc`, `oneAMid`, `oneADec` on workspaces `OneW1 d N'`, `OneAWork2 d N'`
   and their composition `oneACircuitChannel`.  In `UBTheorems` (which imports both `UBOneA` and
   `UBTree`),
   `circ : OneAData d (N' + 1) := ⟨OneW1 d N', OneAWork2 d N', oneAEnc d N', oneAMid d N', oneADec d N'⟩`
   satisfies `oneAChannel circ A B hA hB = oneACircuitChannel d N' A B hA hB` by `rfl`, so
   `UBTree.exists_tree_oneA_error circ` combines directly with `oneA_error`.
2. `oneA_error` drops the unused hypothesis `2 ≤ d`: `[NeZero d]` suffices (as in `UBMoments`),
   covering `d = 1` and `N' = 0` (`N = 1` port).
3. The module is split into `UBOneAA` (stages and Kraus family) and `UBOneA` (routes and error
   bound).

## Contents

* Unused index `OneAU`, junk-dependent Kraus bijection `oneAKbij` (FLAG-8), projection vector
  `oneALam` and its norm `oneALam_norm`;
* Route 1 (exact, `PortData.upper_port`): `oneA_route_one_pt`, `oneA_route_one`;
* Route 0 (late, `PortData.port_projection_plain`): `oneA_route_zero_pt`, `oneA_route_zero`;
* Assembly (`UBProjection.projection_bound`, `UBMoments.expect_sqrtGram_middle`):
  `oneA_projKraus`, `oneA_gram_defect`, **`oneA_error`**.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Kraus bijection and projection vector (UB plan §2.10, FLAG-8) -/

/-- Unused Kraus indices of the one-`A` circuit: the `N'` unselected `B` environments and the
discarded junk `OneAJunk d N'` (`(α, β, γ)`). -/
abbrev OneAU (d N' : ℕ) (J : Type) : Type :=
  (Fin N' → J) × OneAJunk d N'

/-- **Junk-dependent Kraus bijection** (UB plan §2.10, FLAG-8): split the `N' + 1` `B`
environments at the port index `s = zcSlot ξ.alpha` saved in `α`, keeping `(i, j s)` as the
selected switch environments and `(removeNth s j, ξ)` as the unused registers. -/
def oneAKbij (d N' : ℕ) (I J : Type) :
    I × (Fin (N' + 1) → J) × OneAJunk d N' ≃ OneAU d N' J × (I × J) where
  toFun q := (((zcSlot q.2.2.alpha).removeNth q.2.1, q.2.2), (q.1, q.2.1 (zcSlot q.2.2.alpha)))
  invFun p := (p.2.1, Fin.insertNth (zcSlot p.1.2.alpha) p.2.2 p.1.1, p.1.2)
  left_inv q := by
    rcases q with ⟨i, j, ξ⟩
    simp
  right_inv p := by
    rcases p with ⟨⟨j', ξ⟩, ⟨i, jj⟩⟩
    simp

@[simp] theorem oneAKbij_symm_apply (d N' : ℕ) {I J : Type} (u : OneAU d N' J) (i : I) (jj : J) :
    (oneAKbij d N' I J).symm (u, (i, jj)) =
      (i, Fin.insertNth (zcSlot u.2.alpha) jj u.1, u.2) :=
  rfl

/-- **Projection vector on the unused registers** (UB plan §2.10):
`λ (j', (α, β, γ)) = [β = z0][γ = blank] λ_B(α, j')`. -/
def oneALam (d N' : ℕ) [NeZero d] {J : Type} (B : J → CMatrix (Fin d)) (u : OneAU d N' J) : ℂ :=
  if u.2.beta = z0 d N' ∧ u.2.gamma = blank d N' then
    (middleData d N').junkVecZ B u.2.alpha u.1
  else 0

/-- `oneALam` is a unit vector (`PortData.junkVecZ_norm`). -/
theorem oneALam_norm (d N' : ℕ) [NeZero d] {J : Type} [Fintype J]
    (B : J → CMatrix (Fin d)) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ u : OneAU d N' J, ‖oneALam d N' B u‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [OneAJunk.sum_eq]
  have hinner : ∀ (j' : Fin N' → J) (α : ZC d N'),
      ∑ β : ZC d N', ∑ γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d),
        ‖oneALam d N' B (j', OneAJunk.mk α β γ)‖ ^ 2 =
        ‖(middleData d N').junkVecZ B α j'‖ ^ 2 := by
    intro j' α
    rw [Fintype.sum_eq_single (z0 d N')]
    · rw [Fintype.sum_eq_single (blank d N')]
      · simp [oneALam]
      · intro γ hγ
        simp [oneALam, hγ]
    · intro β hβ
      refine Finset.sum_eq_zero fun γ _ => ?_
      simp [oneALam, hβ]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  exact (middleData d N').junkVecZ_norm hB

/-! ### Route 1 (control `1`: `B` then `A`, exact) -/

/-- **Route 1, pointwise** (UB plan §2.10): before projecting, branch `c = 1` equals
`λ_u • (A_i B_jj)`.

Proof sketch.  Write `u = (j', ξ)` and `j = Fin.insertNth (zcSlot ξ.alpha) jj j'`.
1. `(TC.piKraus B j ⊗ₖ 1) * oneAEnc1`: `TC.piKraus B j = prodOp (B ∘ j)` commutes past
   `√G_B ⊗ₖ 1`, and `PortData.progT_apply_env` identifies `(1 ⊗ prodOp (B ∘ j)) * T̂_B` with
   slice `j` of `progT B`.
2. Applying `oneAMid1` (`oneAMid1_apply`) leaves `[raw = blank] · (U_B (√G_B ⊗ 1) T_B)_j`, which
   at `z = ξ.alpha` is `[raw = blank]` times entry `((f 0, ξ.alpha), (jj, j'))` of
   `decoderEnv J * ((√G_B ⊗ 1) ⊗ 1) * progT B = junkMap B * stine B` (`PortData.upper_port`),
   that is `[raw = blank] · λ_B(ξ.alpha, j') · B_jj`.
3. `TC.piKraus A (fun _ => i) ⊗ₖ 1` applies `A_i` on the `Fin 1 → Fin d` slot, giving `A_i B_jj`.
4. `TC.krausOf oneADec1 ξ` (`oneADec1_apply`) sets `zslot = ξ.alpha`, `raw = ξ.gamma`, and
   enforces `ξ.beta = z0`, leaving `oneALam u • (A_i * B_jj)`. -/
private theorem sum_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

private theorem sum_one_kron_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (k : p) (i : m) (f : p × n → ℂ) :
    ∑ b : p × n, ((1 : Matrix p p ℂ) ⊗ₖ A) (k, i) b * f b = ∑ a, A i a * f (k, a) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro b hb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]

private theorem step_enc (d N' : ℕ) [NeZero d] {J : Type} [Fintype J] [DecidableEq J]
    (P : PortData d N') (B : J → CMatrix (Fin d))
    (S : CMatrix (Fin d × (Fin (N' + 1) → Fin d))) (j : Fin (N' + 1) → J)
    (o : Fin (N' + 1) → Fin d) (p : Fin d × (Fin (N' + 1) → Fin d)) (t : Fin d) :
    ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
        Matrix.reindex (UBOneAAux.progToB1 d N') (Equiv.refl (Fin d))
          ((S ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * P.progHat)) (o, p) t =
      (((S ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
        (1 : CMatrix (Fin (N' + 1) → J))) * P.progT B) ((p, o), j) t := by
  rw [Matrix.mul_apply, sum_kron_one_mul]
  calc ∑ o' : Fin (N' + 1) → Fin d,
          TC.piKraus B j o o' *
            ((S ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * P.progHat) (p, o') t
      = ∑ o' : Fin (N' + 1) → Fin d,
          prodOp (fun r => B (j r)) o o' *
            ∑ q : Fin d × (Fin (N' + 1) → Fin d), S p q * P.progHat (q, o') t := by
        refine Finset.sum_congr rfl fun o' _ => ?_
        rw [Matrix.mul_apply, sum_kron_one_mul]
        rfl
    _ = ∑ q : Fin d × (Fin (N' + 1) → Fin d),
          S p q * ∑ o' : Fin (N' + 1) → Fin d, prodOp (fun r => B (j r)) o o' * P.progHat (q, o') t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun o' _ => ?_
        ring
    _ = ∑ q : Fin d × (Fin (N' + 1) → Fin d), S p q * P.progT B ((q, o), j) t := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [P.progT_apply_env B (q, o) j t, Matrix.mul_apply, sum_one_kron_mul]
    _ = (((S ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : CMatrix (Fin (N' + 1) → J))) * P.progT B) ((p, o), j) t := by
        rw [Matrix.mul_apply, sum_kron_one_mul, sum_kron_one_mul]

private theorem sum_fin1 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 1 → α) → M) :
    ∑ g : Fin 1 → α, f g = ∑ a : α, f (fun _ => a) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) f (fun a => f (fun _ => a)) fun g => by
    congr 1
    funext s
    rw [Fin.eq_zero s]
    rfl

private theorem piKraus_fin1_apply {d : ℕ} {I : Type} (A : I → CMatrix (Fin d))
    (i : I) (f f' : Fin 1 → Fin d) :
    TC.piKraus A (fun _ : Fin 1 => i) f f' = A i (f 0) (f' 0) := by
  simp [TC.piKraus_apply]

theorem oneA_route_one_pt (d N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (u : OneAU d N' J) (i : I) (jj : J) :
    oneAK1 d N' A B ((oneAKbij d N' I J).symm (u, (i, jj))) =
      oneALam d N' B u • (A i * B jj) := by
  rcases u with ⟨j', ξ⟩
  let P := middleData d N'
  let j : Fin (N' + 1) → J := Fin.insertNth (zcSlot ξ.alpha) jj j'
  have henc : ∀ (o : Fin (N' + 1) → Fin d) (p : Fin d × (Fin (N' + 1) → Fin d)) (t : Fin d),
      ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
          oneAEnc1 d N') (o, p) t =
        (((P.sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : CMatrix (Fin (N' + 1) → J))) * P.progT B) ((p, o), j) t :=
    fun o p t => step_enc d N' P B P.sqrtGram j o p t
  have hmid : ∀ (f : Fin 1 → Fin d) (r : OneARawZ d N') (t : Fin d),
      r.zslot = ξ.alpha →
      (oneAMid1 d N' *
          ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
            oneAEnc1 d N')) (f, r) t =
        if r.raw = blank d N' then P.junkVecZ B ξ.alpha j' * B jj (f 0) t else 0 := by
    intro f r t hrz
    rw [Matrix.mul_apply]
    by_cases hraw : r.raw = blank d N'
    · rw [if_pos hraw]
      have h1 : ∑ q : UBOneAAux.OneB1 d N',
          oneAMid1 d N' (f, r) q *
            ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
              oneAEnc1 d N') q t =
          (P.decoderEnv J *
            ((P.sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : CMatrix (Fin (N' + 1) → J))) *
            P.progT B) ((f 0, ξ.alpha), (jj, j')) t := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        conv_rhs => rw [Fintype.sum_prod_type_right]
        rw [Fintype.sum_eq_single j]
        · conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun o _ => ?_
          rw [oneAMid1_apply, if_pos hraw, hrz, henc, P.decoderEnv_apply, if_pos rfl]
        · intro e he
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [P.decoderEnv_apply, if_neg he.symm, zero_mul]
      rw [h1, P.upper_port B, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_eq_single (f 0)]
      · rw [Fintype.sum_eq_single jj]
        · simp [PortData.junkMap_apply, stine_apply]
        · intro j₁ hj₁
          simp [PortData.junkMap_apply, hj₁.symm]
      · intro t₁ ht₁
        refine Finset.sum_eq_zero fun j₁ _ => ?_
        simp [PortData.junkMap_apply, ht₁.symm]
    · rw [if_neg hraw]
      refine Finset.sum_eq_zero fun ⟨o, t₁, x⟩ _ => ?_
      rw [oneAMid1_apply, if_neg hraw, zero_mul]
  have hAstep : ∀ (f : Fin 1 → Fin d) (r : OneARawZ d N') (t : Fin d),
      r.zslot = ξ.alpha →
      ((TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
          (oneAMid1 d N' *
            ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
              oneAEnc1 d N'))) (f, r) t =
        if r.raw = blank d N' then P.junkVecZ B ξ.alpha j' * (A i * B jj) (f 0) t else 0 := by
    intro f r t hrz
    rw [Matrix.mul_apply, sum_kron_one_mul, sum_fin1]
    simp_rw [piKraus_fin1_apply, hmid _ r t hrz]
    by_cases hraw : r.raw = blank d N'
    · simp only [if_pos hraw, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      ring
    · simp [if_neg hraw]
  ext t'' t
  rw [oneAKbij_symm_apply]
  change (TC.krausOf (oneADec1 d N') ξ *
      (TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
      oneAMid1 d N' *
      (TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
      oneAEnc1 d N') t'' t = (oneALam d N' B (j', ξ) • (A i * B jj)) t'' t
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_fin1]
  rw [Fintype.sum_eq_single t'']
  · rw [Fintype.sum_eq_single (OneARawZ.mk ξ.gamma ξ.alpha)]
    · rw [TC.krausOf_apply, oneADec1_apply, OneARawZ.raw_mk, OneARawZ.zslot_mk]
      by_cases hβ : ξ.beta = z0 d N'
      · simp only [hβ, and_self, if_true, one_mul]
        rw [hAstep _ _ t rfl, oneALam, Matrix.smul_apply, smul_eq_mul]
        by_cases hγ : ξ.gamma = blank d N'
        · simp [hβ, hγ, P]
        · simp [hβ, hγ]
      · simp [hβ, oneALam]
    · intro r hr
      rw [TC.krausOf_apply, oneADec1_apply]
      have hne : ¬ (t'' = t'' ∧ ξ.alpha = r.zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = r.raw) := by
        rintro ⟨_, ha, _, hg⟩
        exact hr (OneARawZ.ext hg.symm ha.symm)
      rw [if_neg hne, zero_mul]
  · intro t₁ ht₁
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [TC.krausOf_apply, oneADec1_apply]
    simp [ht₁.symm]

/-- **Route 1, projected** (UB plan module 28: `oneA_route_one`): projecting branch `c = 1` onto
`oneALam` recovers `A_i B_jj` exactly. -/
theorem oneA_route_one (d N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1) (i : I) (jj : J) :
    ∑ u : OneAU d N' J,
        star (oneALam d N' B u) • oneAK1 d N' A B ((oneAKbij d N' I J).symm (u, (i, jj))) =
      A i * B jj := by
  have h1 : ∑ u : OneAU d N' J, star (oneALam d N' B u) * oneALam d N' B u = 1 := by
    have h2 : ∀ u : OneAU d N' J,
        star (oneALam d N' B u) * oneALam d N' B u = ((‖oneALam d N' B u‖ ^ 2 : ℝ) : ℂ) :=
      fun u => by rw [Complex.ofReal_pow, ← starRingEnd_apply, Complex.conj_mul']
    rw [Finset.sum_congr rfl fun u _ => h2 u, ← Complex.ofReal_sum, oneALam_norm d N' B hB,
      Complex.ofReal_one]
  simp_rw [oneA_route_one_pt, smul_smul, ← Finset.sum_smul, h1, one_smul]

/-! ### Route 0 (control `0`: `A` then late `B`) -/

/-- **Route 0, pointwise** (UB plan §2.10): at `u = (j', ξ)`, branch `c = 0` vanishes unless
`ξ.beta = z0` and `ξ.gamma = blank`, in which case it is entry `((t'', ξ.alpha), (jj, j')) t` of
`U_B^ℰ ((A_i ⊗ 1_ℐ) ⊗ 1_{𝒪ℰ}) T_B`.

Proof sketch.  Write `u = (j', ξ)` and `j = Fin.insertNth (zcSlot ξ.alpha) jj j'`.
1. `(TC.piKraus B j ⊗ₖ 1) * oneAEnc0` is slice `j` of `progT B` (`PortData.progT_apply_env`).
2. `oneAMid0` (`oneAMid0_apply`) routes the target to the `A` slot, moves `(ℐ^B, O^B)` to
   `rawslot`, and fixes `Zslot = z0`.
3. `TC.piKraus A (fun _ => i) ⊗ₖ 1` applies `A_i` to the target, matching
   `(((A_i ⊗ 1_ℐ) ⊗ 1_𝒪) ⊗ 1_ℰ) * progT B` at environment `j`.
4. `TC.krausOf oneADec0 ξ` (`oneADec0_apply`) enforces `ξ.beta = z0 ∧ ξ.gamma = blank` and
   applies `U_B` to `(target, rawslot)`; by `PortData.decoderEnv_apply`, `decoderEnv J` selects
   the environment `e = Fin.insertNth (zcSlot ξ.alpha) jj j' = j`. -/
theorem oneA_route_zero_pt (d N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (u : OneAU d N' J) (i : I) (jj : J) (t'' t : Fin d) :
    oneAK0 d N' A B ((oneAKbij d N' I J).symm (u, (i, jj))) t'' t =
      if u.2.beta = z0 d N' ∧ u.2.gamma = blank d N' then
        ((middleData d N').decoderEnv J *
            (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
            (middleData d N').progT B)
          ((t'', u.2.alpha), (jj, u.1)) t
      else 0 := by
  rcases u with ⟨j', ξ⟩
  let P := middleData d N'
  let j : Fin (N' + 1) → J := Fin.insertNth (zcSlot ξ.alpha) jj j'
  have henc : ∀ (o : Fin (N' + 1) → Fin d) (p : Fin d × (Fin (N' + 1) → Fin d)) (t₀ : Fin d),
      ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
          oneAEnc0 d N') (o, p) t₀ = P.progT B ((p, o), j) t₀ := by
    intro o p t₀
    have h := step_enc d N' P B 1 j o p t₀
    simpa only [Matrix.one_kronecker_one, Matrix.one_mul, oneAEnc0] using h
  have hmid : ∀ (f : Fin 1 → Fin d) (r : OneARawZ d N') (t₀ : Fin d),
      (oneAMid0 d N' *
          ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
            oneAEnc0 d N')) (f, r) t₀ =
        if r.zslot = z0 d N' then P.progT B (((f 0, r.raw.1), r.raw.2), j) t₀ else 0 := by
    intro f r t₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single r.raw.2]
    · rw [Fintype.sum_prod_type, Fintype.sum_eq_single (f 0)]
      · rw [Fintype.sum_eq_single r.raw.1]
        · rw [oneAMid0_apply, henc]
          by_cases hz : r.zslot = z0 d N'
          · simp [hz]
          · simp [hz]
        · intro x hx
          rw [oneAMid0_apply]
          have hne : ¬ (f 0 = f 0 ∧ r.raw = (x, r.raw.2) ∧ r.zslot = z0 d N') := by
            rintro ⟨_, hr, _⟩
            exact hx (congrArg Prod.fst hr).symm
          rw [if_neg hne, zero_mul]
      · intro t₁ ht₁
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [oneAMid0_apply]
        simp [ht₁.symm]
    · intro o ho
      refine Finset.sum_eq_zero fun ⟨t₁, x⟩ _ => ?_
      rw [oneAMid0_apply]
      have hne : ¬ (f 0 = t₁ ∧ r.raw = (x, o) ∧ r.zslot = z0 d N') := by
        rintro ⟨_, hr, _⟩
        exact ho (congrArg Prod.snd hr).symm
      rw [if_neg hne, zero_mul]
  have hAstep : ∀ (f : Fin 1 → Fin d) (r : OneARawZ d N') (t₀ : Fin d),
      ((TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
          (oneAMid0 d N' *
            ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
              oneAEnc0 d N'))) (f, r) t₀ =
        if r.zslot = z0 d N' then
          ((((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
            P.progT B) (((f 0, r.raw.1), r.raw.2), j) t₀
        else 0 := by
    intro f r t₀
    rw [Matrix.mul_apply, sum_kron_one_mul, sum_fin1]
    simp_rw [piKraus_fin1_apply, hmid _ r t₀]
    by_cases hz : r.zslot = z0 d N'
    · simp only [if_pos hz]
      rw [Matrix.mul_apply, sum_kron_one_mul, sum_kron_one_mul, sum_kron_one_mul]
    · simp [if_neg hz]
  rw [oneAKbij_symm_apply]
  change (TC.krausOf (oneADec0 d N') ξ *
      (TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
      oneAMid0 d N' *
      (TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
      oneAEnc0 d N') t'' t = _
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hβγ : ξ.beta = z0 d N' ∧ ξ.gamma = blank d N'
  · rw [if_pos hβγ]
    rw [sum_fin1]
    let eRawZ : OneARawZ d N' ≃
        ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N' := Equiv.refl _
    have hsum_r : ∀ t₁ : Fin d,
        ∑ r : OneARawZ d N',
          TC.krausOf (oneADec0 d N') ξ t'' (fun _ : Fin 1 => t₁, r) *
            ((TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
              (oneAMid0 d N' *
                ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
                  oneAEnc0 d N'))) (fun _ : Fin 1 => t₁, r) t =
        ∑ x : Fin (N' + 1) → Fin d, ∑ o : Fin (N' + 1) → Fin d,
          P.decoder (t'', ξ.alpha) ((t₁, x), o) *
            ((((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
              P.progT B) (((t₁, x), o), j) t := by
      intro t₁
      trans ∑ p : ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N',
          TC.krausOf (oneADec0 d N') ξ t'' (fun _ : Fin 1 => t₁, OneARawZ.mk p.1 p.2) *
            ((TC.piKraus A (fun _ : Fin 1 => i) ⊗ₖ (1 : CMatrix (OneARawZ d N'))) *
              (oneAMid0 d N' *
                ((TC.piKraus B j ⊗ₖ (1 : CMatrix (Fin d × (Fin (N' + 1) → Fin d)))) *
                  oneAEnc0 d N'))) (fun _ : Fin 1 => t₁, OneARawZ.mk p.1 p.2) t
      · exact Fintype.sum_equiv eRawZ _ _ fun _ => rfl
      rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single (z0 d N')]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
        rw [TC.krausOf_apply, oneADec0_apply, OneARawZ.raw_mk, OneARawZ.zslot_mk,
          hAstep _ _ t]
        simp [hβγ, P]
      · intro z hz
        refine Finset.sum_eq_zero fun raw _ => ?_
        rw [hAstep _ _ t, OneARawZ.zslot_mk, if_neg hz, mul_zero]
    simp_rw [hsum_r]
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single j]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun o _ => ?_
      rw [P.decoderEnv_apply, if_pos rfl]
    · intro e he
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [P.decoderEnv_apply, if_neg he.symm, zero_mul]
  · rw [if_neg hβγ]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun r _ => ?_
    rw [TC.krausOf_apply, oneADec0_apply, hAstep f r t]
    by_cases hz : r.zslot = z0 d N'
    · rw [if_pos hz, hz, if_neg hβγ, zero_mul]
    · rw [if_neg hz, mul_zero]

/-- **Route 0, projected** (UB plan module 28: `oneA_route_zero`): projecting branch `c = 0` onto
`oneALam` gives `B_jj (E_B √G_B) A_i`.

Proof sketch.  Entrywise at `(t'', t)`.  Expand `oneALam` and `oneA_route_zero_pt` with
`OneAJunk.sum_eq`: the sums over `β` and `γ` collapse to `(z0, blank)`, leaving
`∑ α, ∑ j', star (junkVecZ B α j') * (decoderEnv J * (((A i ⊗ 1) ⊗ 1) ⊗ 1) * progT B) ((t'', α), (jj, j')) t`,
which is entry `(t'', jj) t` of `(junkMap B)ᴴ * decoderEnv J * (((A i ⊗ 1) ⊗ 1) ⊗ 1) * progT B`
(`PortData.junkMap_apply`).  Apply `PortData.port_projection_plain hB (A i ⊗ₖ 1)` and
`PortData.expect_mul_kronecker_one`: the result is `(stine B * (E_B √G_B * A i)) (t'', jj) t =
(B jj * E_B √G_B * A i) t'' t`. -/
theorem oneA_route_zero (d N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1) (i : I) (jj : J) :
    ∑ u : OneAU d N' J,
        star (oneALam d N' B u) • oneAK0 d N' A B ((oneAKbij d N' I J).symm (u, (i, jj))) =
      B jj * (middleData d N').expect (middleData d N').sqrtGram * A i := by
  let P := middleData d N'
  ext t'' t
  have hlhs : (∑ u : OneAU d N' J,
        star (oneALam d N' B u) • oneAK0 d N' A B ((oneAKbij d N' I J).symm (u, (i, jj)))) t'' t =
      ∑ α : ZC d N', ∑ j' : Fin N' → J,
        star (P.junkVecZ B α j') *
          (P.decoderEnv J *
            (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
            P.progT B) ((t'', α), (jj, j')) t := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hinner : ∀ (j' : Fin N' → J),
        ∑ ξ : OneAJunk d N',
          star (oneALam d N' B (j', ξ)) *
            oneAK0 d N' A B ((oneAKbij d N' I J).symm ((j', ξ), (i, jj))) t'' t =
        ∑ α : ZC d N',
          star (P.junkVecZ B α j') *
            (P.decoderEnv J *
              (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
              P.progT B) ((t'', α), (jj, j')) t := by
      intro j'
      rw [OneAJunk.sum_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_eq_single (z0 d N')]
      · rw [Fintype.sum_eq_single (blank d N')]
        · rw [oneA_route_zero_pt]
          simp [oneALam, P]
        · intro γ hγ
          simp [oneALam, hγ]
      · intro β hβ
        refine Finset.sum_eq_zero fun γ _ => ?_
        simp [oneALam, hβ]
    simp_rw [hinner]
    exact Finset.sum_comm
  have hproj : ((P.junkMap B)ᴴ * P.decoderEnv J *
        (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        P.progT B) (t'', jj) t =
      ∑ α : ZC d N', ∑ j' : Fin N' → J,
        star (P.junkVecZ B α j') *
          (P.decoderEnv J *
            (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
            P.progT B) ((t'', α), (jj, j')) t := by
    have hassoc : (P.junkMap B)ᴴ * P.decoderEnv J *
        (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        P.progT B =
      (P.junkMap B)ᴴ * (P.decoderEnv J *
        (((A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
          (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        P.progT B) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_eq_single t'']
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single jj]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        simp [Matrix.conjTranspose_apply, PortData.junkMap_apply]
      · intro j₁ hj₁
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Matrix.conjTranspose_apply, PortData.junkMap_apply, hj₁]
    · intro t₁ ht₁
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ⟨j₁, j'⟩ _ => ?_
      simp [Matrix.conjTranspose_apply, PortData.junkMap_apply, ht₁]
  rw [hlhs, ← hproj, P.port_projection_plain hB (A i ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))),
    P.expect_mul_kronecker_one, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [stine_apply, Matrix.mul_apply]
  rfl

/-! ### Projection bound and the one-`A` error estimate (L9) -/

/-- The projected Kraus operators of the one-`A` circuit are `ctrl (B_jj E_B(√G_B) A_i) (A_i B_jj)`. -/
theorem oneA_projKraus (d N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1) (q : I × J) :
    projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q =
      ctrl (B q.2 * (middleData d N').expect (middleData d N').sqrtGram * A q.1)
        (A q.1 * B q.2) := by
  rw [projKraus_apply]
  simp_rw [oneA_ctrl, ← ctrl_smul]
  rw [← ctrl_sum, oneA_route_zero d N' A B hB q.1 q.2, oneA_route_one d N' A B hB q.1 q.2]

/-- **Gram defect of the one-`A` circuit** (UB plan §2.10, `δ₁ ≤ (25/6) a_B²`).

Proof sketch.  By `oneA_projKraus`, `switchKrausFull_eq_ctrl` and `ctrl_sub`, the difference at
`q = (i, jj)` is `ctrl (B jj * E_B(√G_B) * A i - B jj * A i) 0`.  By `expect_sqrtGram_middle`,
`E_B √G_B = (γ : ℂ) • 1` with `γ = kappa d N' TC.pf`, so the `c = 0` block is
`((γ - 1 : ℝ) : ℂ) • (B jj * A i)`.  Summing `(·)ᴴ * (·)` over `q : I × J` (`ctrl_conjTranspose`,
`ctrl_mul`, `ctrl_sum`) gives `ctrl (((1 - γ)² : ℝ) • ∑_{i,jj} (B jj * A i)ᴴ * (B jj * A i)) 0 =
ctrl (((1 - γ)² : ℝ) • 1) 0` (using `hB` and `hA`).  Since `0 ≤ 1 - γ ≤ (25/6) a_B²`
(`kappa_pf_le_one`, `one_sub_kappa_pf_le`), `ctrl_le_ctrl` and `ctrl_smul_one` close the bound. -/
theorem oneA_gram_defect (d N' : ℕ) [NeZero d] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ q : I × J,
        (projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q -
            switchKrausFull (A q.1) (B q.2))ᴴ *
          (projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q -
            switchKrausFull (A q.1) (B q.2)) ≤
      (((25 / 6 * aB d N' ^ 2) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 2 × Fin d)) := by
  let γ : ℝ := kappa d N' TC.pf
  have hdiff : ∀ q : I × J,
      projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q -
        switchKrausFull (A q.1) (B q.2) =
      ctrl (((γ - 1 : ℝ) : ℂ) • (B q.2 * A q.1)) 0 := by
    intro q
    rw [oneA_projKraus d N' A B hB q, expect_sqrtGram_middle, switchKrausFull_eq_ctrl, ← ctrl_sub,
      sub_self]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
  have hterm : ∀ q : I × J,
      (projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q -
          switchKrausFull (A q.1) (B q.2))ᴴ *
        (projKraus (oneAKfull d N' A B) (oneAKbij d N' I J) (oneALam d N' B) q -
          switchKrausFull (A q.1) (B q.2)) =
      ctrl ((((1 - γ) ^ 2 : ℝ) : ℂ) • ((A q.1)ᴴ * ((B q.2)ᴴ * B q.2) * A q.1)) 0 := by
    intro q
    rw [hdiff q, ctrl_conjTranspose, ctrl_mul, Matrix.conjTranspose_zero, Matrix.mul_zero,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hsc : star ((γ - 1 : ℝ) : ℂ) * ((γ - 1 : ℝ) : ℂ) = (((1 - γ) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [hsc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsum : ∑ q : I × J, (A q.1)ᴴ * ((B q.2)ᴴ * B q.2) * A q.1 = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : I, ∑ j : J, (A i)ᴴ * ((B j)ᴴ * B j) * A i
        = ∑ i : I, (A i)ᴴ * (∑ j : J, (B j)ᴴ * B j) * A i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i : I, (A i)ᴴ * A i := by
          simp only [hB, Matrix.mul_one]
      _ = 1 := hA
  simp_rw [hterm]
  rw [← ctrl_sum, ← Finset.smul_sum, hsum, Finset.sum_const_zero, ← ctrl_smul_one]
  have hsq : (1 - γ) ^ 2 ≤ (25 / 6 * aB d N' ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 kappa_pf_le_one) one_sub_kappa_pf_le 2
  refine ctrl_le_ctrl ?_ ?_
  · rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hsq)
  · rw [Matrix.le_iff, sub_zero]
    have h0 : (0 : ℝ) ≤ (25 / 6 * aB d N' ^ 2) ^ 2 := sq_nonneg _
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast h0)

/-- **One-`A` error bound (UB L9, FLAG-10; module 28 `oneA_error`)**: with `N = N' + 1` parallel
calls to `B` and one call to `A`, the one-`A` circuit simulates `SW[A,B]` for every pair of
channels `(A, B)` with half diamond error at most `(25/3)(d²/N)²`. -/
theorem oneA_error (d N' : ℕ) [NeZero d] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (oneACircuitChannel d N' A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB) ≤
      25 / 3 * ((d : ℝ) ^ 2 / ((N' : ℝ) + 1)) ^ 2 := by
  have hδ : 0 ≤ 25 / 6 * aB d N' ^ 2 := by positivity
  have h := projection_bound
    (oneACircuitChannel d N' A B hA hB) (fullSwitchChannel A B hA hB)
    (oneAKfull d N' A B) (fun q : I × J => switchKrausFull (A q.1) (B q.2))
    (oneA_map d N' A B hA hB) rfl
    (oneAKbij d N' I J) (oneALam d N' B) (oneALam_norm d N' B hB)
    hδ (oneA_gram_defect d N' A B hA hB)
  rw [← aB_def]
  linarith

end

end Indefinite.UB
