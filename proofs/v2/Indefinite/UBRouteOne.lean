import Indefinite.UBThreeBatchCircuit

/-!
# Three-batch circuit, route 1 (`UBRouteOne`)

Upper-bound track, wave 3.  Defines the unused Kraus index type `Ubig`, the junk-dependent Kraus
bijection `kbij` and the projection unit vector `lam` shared by both routes of the three-batch
circuit (`UBThreeBatchCircuit.circuit`), and proves that route `1` (control `|1⟩`, `B` then `A`)
is exact: pointwise `K1 (kbij.symm (u, (i, jj))) = lam u • (A i * B jj)` (`route_one`), and after
projecting onto `lam`, `∑ u, star (lam u) • K1 (kbij.symm (u, (i, jj))) = A i * B jj`
(`proj_route_one`).

**Paper.**
* Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`, Figure
  `batches`): "The lower route is exact since `U J = Λ_A V`."
* Appendix G.1 (`sections/decoder.tex`, `app:ports`): "In the proof we permute the environments
  by the saved index, a single operation on discarded registers common to both routes."
* Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): "In the lower row of the circuit the
  first program stays untouched and the second decodes exactly. … The projected map on the two
  routes is therefore `|0⟩⟨0| ⊗ V_B M + |1⟩⟨1| ⊗ V_A V_B`, with selected environments ordered
  identically on both routes."

**Plan.**  Tier C outline, Part 5.5, row `UBRouteOne` ("`kbij`, `lam`, `proj_route_one`";
imports `UBThreeBatchCircuit`).  Source plan upper-bound outline: §1.2 (S8, S9, C1, C2), §2.9
((K) "Kraus bijection and projection vector", (R1) "Route 1 is exact", FLAG-8, FLAG-9, FLAG-21)
and §5.2, module 25 (`Ubig`, `kbij`, `lam`, `lam_norm`, `route_one`, `proj_route_one`).
Consumer: `UBThreeBatchTheorem` (which combines `kbij`, `lam`, `lam_norm` and `proj_route_one`
with `UBRouteZero.proj_route_zero` and `UBProjection.projection_bound`).

## Conventions

* As in `UBThreeBatchCircuit`, the discarded junk register is `TBJunk d m' N'` (definitionally
  equal to `Junk d m' N'`, with compact `Fintype` and `DecidableEq` instances and accessors
  `zA`, `alpha`, `beta`, `gamma`, `i1`, `o1`).  `Ubig` is an `abbrev` for the 4-tuple
  `(Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N'`, so its `Fintype` instance
  synthesizes directly and it is definitionally equal to the explicit product type.
* All statements hold for every `d ≥ 1` (`[NeZero d]`) and every `m', N' : ℕ` (including
  `d = 1`, `m' = 0`, `N' = 0`).  `route_one` requires no completeness hypothesis on `A` or `B`
  (`PortData.upper_port` needs none); `lam_norm` and `proj_route_one` assume completeness of both
  `A` and `B`.

## Contents

* Unused index `Ubig`, junk-dependent Kraus bijection `kbij` (`kbij_apply`, `kbij_symm_apply`),
  projection vector `lam` (`lam_apply`) and its unit-norm lemma `lam_norm`;
* In `UBRouteOneAux`: the single-slice form `upper_port_slice` of `PortData.upper_port`, and the
  stage contractions `route_one_stage12` (first `A` batch + `mid1_1` + `B` batch) and
  `route_one_stage123` (adding `mid2_1` + second `A` batch, decoding `B` via `upper_port_slice`);
* **`route_one`** (pointwise exactness of branch `c = 1`) and **`proj_route_one`** (projected
  exactness, proved directly from `route_one` and `lam_norm`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Kraus bijection and projection vector (UB plan §2.9 (K), FLAG-8, FLAG-21) -/

/-- Unused Kraus indices of the three-batch circuit (UB plan §2.9 (K)): the first `A`-batch
environments `i₁`, the `N'` unselected `B` environments `j'`, the `m'` unselected second `A`-batch
environments `i₂'`, and the discarded junk `ξ : TBJunk d m' N'` (`(Z_A, α, β, γ, ℐ¹, O¹)`). -/
abbrev Ubig (d m' N' : ℕ) (I J : Type) : Type :=
  (Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N'

/-- **Junk-dependent Kraus bijection** (UB plan §2.9 (K), FLAG-8; module 25 `kbij`):
split the `B` environments `j` at `sB = zcSlot ξ.alpha` and the second `A`-batch environments `i₂`
at `sA = zcSlot ξ.zA`, keeping `(i₂ sA, j sB)` as the selected switch environments `(i, jj)` and
`(i₁, removeNth sB j, removeNth sA i₂, ξ)` as the unused indices `Ubig`. -/
def kbij (d m' N' : ℕ) (I J : Type) :
    (Fin (m' + 1) → I) × (Fin (N' + 1) → J) × (Fin (m' + 1) → I) × TBJunk d m' N' ≃
      Ubig d m' N' I J × (I × J) where
  toFun q :=
    ((q.1, (zcSlot q.2.2.2.alpha).removeNth q.2.1, (zcSlot q.2.2.2.zA).removeNth q.2.2.1,
      q.2.2.2), (q.2.2.1 (zcSlot q.2.2.2.zA), q.2.1 (zcSlot q.2.2.2.alpha)))
  invFun p :=
    (p.1.1, Fin.insertNth (zcSlot p.1.2.2.2.alpha) p.2.2 p.1.2.1,
      Fin.insertNth (zcSlot p.1.2.2.2.zA) p.2.1 p.1.2.2.1, p.1.2.2.2)
  left_inv q := by
    rcases q with ⟨i₁, j, i₂, ξ⟩
    simp
  right_inv p := by
    rcases p with ⟨⟨i₁, j', i₂', ξ⟩, ⟨i, jj⟩⟩
    simp

@[simp] theorem kbij_apply (d m' N' : ℕ) {I J : Type}
    (i₁ : Fin (m' + 1) → I) (j : Fin (N' + 1) → J) (i₂ : Fin (m' + 1) → I) (ξ : TBJunk d m' N') :
    kbij d m' N' I J (i₁, j, i₂, ξ) =
      ((i₁, (zcSlot ξ.alpha).removeNth j, (zcSlot ξ.zA).removeNth i₂, ξ),
        (i₂ (zcSlot ξ.zA), j (zcSlot ξ.alpha))) :=
  rfl

@[simp] theorem kbij_symm_apply (d m' N' : ℕ) {I J : Type}
    (u : Ubig d m' N' I J) (i : I) (jj : J) :
    (kbij d m' N' I J).symm (u, (i, jj)) =
      (u.1, Fin.insertNth (zcSlot u.2.2.2.alpha) jj u.2.1,
        Fin.insertNth (zcSlot u.2.2.2.zA) i u.2.2.1, u.2.2.2) :=
  rfl

/-- **Projection vector on the unused registers** (UB plan §2.9 (K), FLAG-21; module 25 `lam`):
`λ (i₁, j', i₂', ξ) = [ξ.β = z0][ξ.γ = blank] · progCalls¹_A(ξ.i1, ξ.o1, i₁) · λ_A(ξ.zA, i₂') ·
λ_B(ξ.alpha, j')`. -/
def lam (d m' N' : ℕ) [NeZero d] {I J : Type}
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (u : Ubig d m' N' I J) : ℂ :=
  if u.2.2.2.beta = z0 d N' ∧ u.2.2.2.gamma = blank d N' then
    progCalls (bellData d m').rt A u.2.2.2.i1 u.2.2.2.o1 u.1 *
      (bellData d m').junkVecZ A u.2.2.2.zA u.2.2.1 *
      (middleData d N').junkVecZ B u.2.2.2.alpha u.2.1
  else 0

@[simp] theorem lam_apply (d m' N' : ℕ) [NeZero d] {I J : Type}
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j' : Fin N' → J) (i₂' : Fin m' → I) (ξ : TBJunk d m' N') :
    lam d m' N' A B (i₁, j', i₂', ξ) =
      if ξ.beta = z0 d N' ∧ ξ.gamma = blank d N' then
        progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁ *
          (bellData d m').junkVecZ A ξ.zA i₂' *
          (middleData d N').junkVecZ B ξ.alpha j'
      else 0 :=
  rfl

/-- **`lam` is a unit vector** (UB plan §2.9 (K), module 25 `lam_norm`):
`∑ u, ‖lam A B u‖² = 1` as a product of three unit vectors (`PortData.progCalls_norm` on the
first `A` program, `PortData.junkVecZ_norm` on the second `A` program, and `PortData.junkVecZ_norm`
on the `B` program).

Proof sketch.  Expand `Ubig` with `Fintype.sum_prod_type` and `TBJunk.sum_eq`.  The sums over `β`
and `γ` collapse to `(z0 d N', blank d N')`.  By `norm_mul` and `mul_pow`, the remaining sevenfold
sum factors into
`(∑ i1 o1 i₁, ‖progCalls (bellData d m').rt A i1 o1 i₁‖²) *
 (∑ zA i₂', ‖(bellData d m').junkVecZ A zA i₂'‖²) *
 (∑ α j', ‖(middleData d N').junkVecZ B α j'‖²)`,
each factor equalling `1` by `PortData.progCalls_norm` and `PortData.junkVecZ_norm`. -/
theorem lam_norm (d m' N' : ℕ) [NeZero d] {I J : Type} [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ u : Ubig d m' N' I J, ‖lam d m' N' A B u‖ ^ 2 = 1 := by
  have h1 : ∑ i₁ : Fin (m' + 1) → I, ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
      ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2 = 1 := by
    calc ∑ i₁ : Fin (m' + 1) → I, ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
          ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2
        = ∑ i1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I, ∑ o1 : Fin (m' + 1) → Fin d,
            ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2 := Finset.sum_comm
      _ = ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
            ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := (bellData d m').progCalls_norm hA
  have h2 : ∑ i₂' : Fin m' → I, ∑ zA : ZC d m',
      ‖(bellData d m').junkVecZ A zA i₂'‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    exact (bellData d m').junkVecZ_norm hA
  have h3 : ∑ j' : Fin N' → J, ∑ α : ZC d N',
      ‖(middleData d N').junkVecZ B α j'‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    exact (middleData d N').junkVecZ_norm hB
  have hstep : ∑ u : Ubig d m' N' I J, ‖lam d m' N' A B u‖ ^ 2 =
      ∑ i₁ : Fin (m' + 1) → I, ∑ j' : Fin N' → J, ∑ i₂' : Fin m' → I,
        ∑ zA : ZC d m', ∑ α : ZC d N', ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
          ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2 *
            ‖(bellData d m').junkVecZ A zA i₂'‖ ^ 2 *
            ‖(middleData d N').junkVecZ B α j'‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂' _ => ?_
    rw [TBJunk.sum_eq]
    refine Finset.sum_congr rfl fun zA _ => Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_eq_single (z0 d N')]
    · rw [Fintype.sum_eq_single (blank d N')]
      · refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun o1 _ => ?_
        simp [lam_apply, mul_pow]
      · intro γ hγ
        refine Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun o1 _ => ?_
        simp [lam_apply, hγ]
    · intro β hβ
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun i1 _ =>
        Finset.sum_eq_zero fun o1 _ => ?_
      simp [lam_apply, hβ]
  rw [hstep]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hmid : ∀ (i₁ : Fin (m' + 1) → I) (j' : Fin N' → J),
      ∑ i₂' : Fin m' → I, ∑ zA : ZC d m',
        (∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
          ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2) *
        ‖(bellData d m').junkVecZ A zA i₂'‖ ^ 2 *
        (∑ α : ZC d N', ‖(middleData d N').junkVecZ B α j'‖ ^ 2) =
      (∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
        ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2) *
      (∑ α : ZC d N', ‖(middleData d N').junkVecZ B α j'‖ ^ 2) := by
    intro i₁ j'
    have hstep1 : ∀ i₂' : Fin m' → I,
        ∑ zA : ZC d m',
          (∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
            ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2) *
          ‖(bellData d m').junkVecZ A zA i₂'‖ ^ 2 *
          (∑ α : ZC d N', ‖(middleData d N').junkVecZ B α j'‖ ^ 2) =
        (∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
          ‖progCalls (bellData d m').rt A i1 o1 i₁‖ ^ 2) *
        (∑ zA : ZC d m', ‖(bellData d m').junkVecZ A zA i₂'‖ ^ 2) *
        (∑ α : ZC d N', ‖(middleData d N').junkVecZ B α j'‖ ^ 2) := by
      intro i₂'
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hstep1]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h2, mul_one]
  simp_rw [hmid, ← Finset.mul_sum, h3, mul_one]
  exact h1

/-! ### Stage-by-stage contraction helpers for route 1 -/

namespace UBRouteOneAux

/-- Single-slice form of eq. `upper-port` (`PortData.upper_port`): contracting `P.decoder (t', z)`
with the slice of `((√G_C ⊗ 1_𝒪) ⊗ 1_ℰ) T_C` at environment `Fin.insertNth (zcSlot z) i e'` gives
`λ_C(z, e') · C_i(t', t)`.  Used twice in route 1: for `middleData d N'` (`B`) in `mid₂` and for
`bellData d m'` (`A`) in `dec`.

Proof sketch.  Evaluate both sides of `P.upper_port C` at entry `((t', z), (i, e')) t`.  On the
LHS, expand `Matrix.mul_apply` with `P.decoderEnv_apply`: the environment sum collapses to
`e = Fin.insertNth (zcSlot z) i e'`.  On the RHS, expand `(P.junkMap C * stine C)` with
`PortData.junkMap_apply` and `stine_apply`: the sum over `(t₁, i₁)` collapses to `(t', i)`. -/
theorem upper_port_slice {d k' : ℕ} (P : PortData d k') {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) (t' : Fin d) (z : ZC d k') (i : I) (e' : Fin k' → I)
    (t : Fin d) :
    ∑ q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d),
        P.decoder (t', z) q *
          (((P.sqrtGram ⊗ₖ
              (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
            (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C)
            (q, Fin.insertNth (zcSlot z) i e') t =
      P.junkVecZ C z e' * C i t' t := by
  have h := congrFun (congrFun (P.upper_port C) ((t', z), (i, e'))) t
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type] at h
  have hlhs : ∑ q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d),
      ∑ e : Fin (k' + 1) → I,
        P.decoderEnv I ((t', z), (i, e')) (q, e) *
          (((P.sqrtGram ⊗ₖ
              (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
            (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C) (q, e) t =
      ∑ q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d),
        P.decoder (t', z) q *
          (((P.sqrtGram ⊗ₖ
              (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
            (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C)
            (q, Fin.insertNth (zcSlot z) i e') t := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single (Fin.insertNth (zcSlot z) i e')]
    · rw [P.decoderEnv_apply, if_pos rfl]
    · intro e he
      rw [P.decoderEnv_apply, if_neg (Ne.symm he), zero_mul]
  have hrhs : (P.junkMap C * stine C) ((t', z), (i, e')) t = P.junkVecZ C z e' * C i t' t := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t']
    · rw [Fintype.sum_eq_single i]
      · simp only [PortData.junkMap_apply, and_self, if_true, stine_apply]
      · intro i₁ hi
        simp only [PortData.junkMap_apply, Ne.symm hi, and_false, if_false, zero_mul]
    · intro t₁ ht
      simp only [PortData.junkMap_apply, Ne.symm ht, false_and, if_false, zero_mul,
        Finset.sum_const_zero]
  rw [← hlhs, h, hrhs]

/-- Stages 1–2 of route 1: `enc`, first `A` batch, `mid₁` (`c = 1`), and `B` batch leave the first
`A` program untouched (`progCalls (bellData d m').rt A w2.i1 w2.o1 i₁`) and prepare `(√G_B ⊗ 1) T_B`
on `(t, ℐ^B, O^B)`.

Proof sketch.  Expand the matrix product over `TBB1 d m'` using `batchB_mul_mid1_1_apply` and
`batchA1_mul_encBranch_apply`.  The conditions `w2.i1 = x₁`, `w2.o1 = o₁` and `t₁ = t` (from
`crossT` = `PortData.progT`) collapse the entire sum to a single term. -/
theorem route_one_stage12 (d m' N' : ℕ) [NeZero d] {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j : Fin (N' + 1) → J)
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') (t : Fin d) :
    (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_1 d m' N') *
        ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
          encBranch d m')) (oB, w2) t =
      ((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
        (middleData d N').progT B) (((w2.t, w2.iB), oB), j) t *
        progCalls (bellData d m').rt A w2.i1 w2.o1 i₁ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single w2.o1]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single t]
    · rw [Fintype.sum_eq_single w2.i1]
      · rw [batchB_mul_mid1_1_apply, if_pos ⟨rfl, rfl⟩, batchA1_mul_encBranch_apply,
          crossT, PortData.progT_apply, if_pos rfl]
      · intro x₁ hx
        rw [batchB_mul_mid1_1_apply, if_neg (fun h => hx h.1.symm), zero_mul]
    · intro t₁ ht
      refine Finset.sum_eq_zero fun x₁ _ => ?_
      rw [batchA1_mul_encBranch_apply, crossT, PortData.progT_apply, if_neg ht, mul_zero]
  · intro o₁ ho
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [batchB_mul_mid1_1_apply, if_neg (fun h => ho h.2.symm), zero_mul]

/-- Stages 1–3 of route 1: adding `mid₂` (`c = 1`) and the second `A` batch decodes `B` via
`upper_port_slice`, enforces `w3.raw = blank`, keeps `(ℐ¹, O¹)` untouched, and applies `crossJ` to
the output of `B jj`.

Proof sketch.  Expand the matrix product over `TBB2 d m' N'` (`Fintype.sum_prod_type`,
`TBW2Tail.sum_eq`) using `batchA2_mul_mid2_1_apply` and `route_one_stage12`.  If
`w3.raw ≠ blank d N'`, every term vanishes.  Otherwise the `i1` and `o1` sums collapse to
`(w3.i1, w3.o1)`, `progCalls` factors out, and swapping `∑ t'` outside `∑ (t₂, iB, oB)` yields
`upper_port_slice (middleData d N') B t' w3.zslot jj j' t = junkVecZ B w3.zslot j' * B jj t' t`. -/
theorem route_one_stage123 (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j' : Fin N' → J) (jj : J) (i₂ : Fin (m' + 1) → I)
    (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N') (t : Fin d) :
    (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_1 d m' N') *
        (((TC.piKraus B (Fin.insertNth (zcSlot w3.zslot) jj j') ⊗ₖ
              (1 : CMatrix (TBW2Tail d m' N'))) * mid1_1 d m' N') *
          ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
            encBranch d m'))) (o₂, w3) t =
      if w3.raw = blank d N' then
        (∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' * B jj t' t) *
          (middleData d N').junkVecZ B w3.zslot j' *
          progCalls (bellData d m').rt A w3.i1 w3.o1 i₁
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [TBW2Tail.sum_eq, batchA2_mul_mid2_1_apply, route_one_stage12,
    TBW2Tail.t_mk, TBW2Tail.i1_mk, TBW2Tail.o1_mk, TBW2Tail.iB_mk]
  by_cases hraw : w3.raw = blank d N'
  · rw [if_pos hraw]
    have hcoll : ∀ oB : Fin (N' + 1) → Fin d, ∀ t₂ : Fin d,
        ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ iB : Fin (N' + 1) → Fin d,
          (if w3.i1 = i1 ∧ w3.o1 = o1 ∧ w3.raw = blank d N' then
            ∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
              (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB)
           else 0) *
          (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
              (middleData d N').progT B) (((t₂, iB), oB),
              Fin.insertNth (zcSlot w3.zslot) jj j') t *
            progCalls (bellData d m').rt A i1 o1 i₁) =
        ∑ iB : Fin (N' + 1) → Fin d,
          (∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
            (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB)) *
          (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
              (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
              (middleData d N').progT B) (((t₂, iB), oB),
              Fin.insertNth (zcSlot w3.zslot) jj j') t *
            progCalls (bellData d m').rt A w3.i1 w3.o1 i₁) := by
      intro oB t₂
      rw [Fintype.sum_eq_single w3.i1]
      · rw [Fintype.sum_eq_single w3.o1]
        · refine Finset.sum_congr rfl fun iB _ => ?_
          rw [if_pos ⟨rfl, rfl, hraw⟩]
        · intro o1 ho
          refine Finset.sum_eq_zero fun iB _ => ?_
          rw [if_neg (fun h => ho h.2.1.symm), zero_mul]
      · intro i1 hi
        refine Finset.sum_eq_zero fun o1 _ => Finset.sum_eq_zero fun iB _ => ?_
        rw [if_neg (fun h => hi h.1.symm), zero_mul]
    calc ∑ oB : Fin (N' + 1) → Fin d, ∑ t₂ : Fin d,
          ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ iB : Fin (N' + 1) → Fin d,
            (if w3.i1 = i1 ∧ w3.o1 = o1 ∧ w3.raw = blank d N' then
              ∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
                (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB)
             else 0) *
            (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                (middleData d N').progT B) (((t₂, iB), oB),
                Fin.insertNth (zcSlot w3.zslot) jj j') t *
              progCalls (bellData d m').rt A i1 o1 i₁)
        = ∑ oB : Fin (N' + 1) → Fin d, ∑ t₂ : Fin d, ∑ iB : Fin (N' + 1) → Fin d,
            (∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
              (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB)) *
            (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                (middleData d N').progT B) (((t₂, iB), oB),
                Fin.insertNth (zcSlot w3.zslot) jj j') t *
              progCalls (bellData d m').rt A w3.i1 w3.o1 i₁) :=
          Finset.sum_congr rfl fun oB _ => Finset.sum_congr rfl fun t₂ _ => hcoll oB t₂
      _ = ∑ t' : Fin d,
            crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
              (∑ q : (Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d),
                (middleData d N').decoder (t', w3.zslot) q *
                  ((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                      (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                    (middleData d N').progT B)
                    (q, Fin.insertNth (zcSlot w3.zslot) jj j') t) *
              progCalls (bellData d m').rt A w3.i1 w3.o1 i₁ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          have hswap : ∀ oB : Fin (N' + 1) → Fin d, ∀ t₂ : Fin d,
              ∑ iB : Fin (N' + 1) → Fin d, ∑ t' : Fin d,
                crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
                  (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB) *
                  (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                      (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                      (middleData d N').progT B) (((t₂, iB), oB),
                      Fin.insertNth (zcSlot w3.zslot) jj j') t *
                    progCalls (bellData d m').rt A w3.i1 w3.o1 i₁) =
              ∑ t' : Fin d, ∑ iB : Fin (N' + 1) → Fin d,
                crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
                  (middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB) *
                  (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                      (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                      (middleData d N').progT B) (((t₂, iB), oB),
                      Fin.insertNth (zcSlot w3.zslot) jj j') t *
                    progCalls (bellData d m').rt A w3.i1 w3.o1 i₁) :=
            fun oB t₂ => Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_congr rfl fun oB _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          have hrhs : ∑ q : (Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d),
              crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
                ((middleData d N').decoder (t', w3.zslot) q *
                  (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                      (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                    (middleData d N').progT B)
                    (q, Fin.insertNth (zcSlot w3.zslot) jj j') t)) *
                progCalls (bellData d m').rt A w3.i1 w3.o1 i₁ =
              ∑ oB : Fin (N' + 1) → Fin d, ∑ t₂ : Fin d, ∑ iB : Fin (N' + 1) → Fin d,
                crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
                  ((middleData d N').decoder (t', w3.zslot) ((t₂, iB), oB) *
                    (((((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ⊗ₖ
                        (1 : Matrix (Fin (N' + 1) → J) (Fin (N' + 1) → J) ℂ)) *
                      (middleData d N').progT B)
                      (((t₂, iB), oB), Fin.insertNth (zcSlot w3.zslot) jj j') t)) *
                  progCalls (bellData d m').rt A w3.i1 w3.o1 i₁ := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_congr rfl fun t₂ _ => Finset.sum_comm, Finset.sum_comm]
          rw [Finset.sum_mul, hrhs]
          refine Finset.sum_congr rfl fun oB _ => Finset.sum_congr rfl fun t₂ _ =>
            Finset.sum_congr rfl fun iB _ => ?_
          ring
      _ = ∑ t' : Fin d,
            crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' *
              ((middleData d N').junkVecZ B w3.zslot j' * B jj t' t) *
              progCalls (bellData d m').rt A w3.i1 w3.o1 i₁ := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [upper_port_slice (middleData d N') B t' w3.zslot jj j' t]
      _ = (∑ t' : Fin d, crossJ m' A (((w3.t, w3.i2), o₂), i₂) t' * B jj t' t) *
            (middleData d N').junkVecZ B w3.zslot j' *
            progCalls (bellData d m').rt A w3.i1 w3.o1 i₁ := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t' _ => ?_
          ring
  · rw [if_neg hraw]
    refine Finset.sum_eq_zero fun oB _ => Finset.sum_eq_zero fun t₂ _ =>
      Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun o1 _ =>
      Finset.sum_eq_zero fun iB _ => ?_
    simp [hraw]

end UBRouteOneAux

/-! ### Route 1 is exact (UB plan §2.9 (R1), S8, C2, module 25) -/

/-- **Route 1, pointwise** (UB plan §2.9 (R1), S8, C2; module 25 `route_one`): before projecting,
branch `c = 1` of the three-batch circuit equals `lam A B u • (A i * B jj)`.  No completeness of
`A` or `B` is needed.

Proof sketch.  Write `u = (i₁, j', i₂', ξ)`, reassociate `K1` into the four chunks
`TC.krausOf (dec1 d m' N') ξ * (stage3 * (stage2 * stage1))`, and expand entry `(tOut, t)` over
`TBB3 d m' N'` (`Fintype.sum_prod_type`, `TBW3Tail.sum_eq`) with `dec1_apply`.  If `ξ.beta ≠ z0`
every term vanishes; otherwise `zslot`, `raw`, `i1`, `o1` collapse to `ξ.alpha`, `ξ.gamma`, `ξ.i1`,
`ξ.o1`, matching `UBRouteOneAux.route_one_stage123`.  If `ξ.gamma ≠ blank` every term vanishes;
otherwise swapping `∑ t'` outside `∑ (t₃, i2₃, o₂)` yields
`UBRouteOneAux.upper_port_slice (bellData d m') A tOut ξ.zA i i₂' t' = junkVecZ A ξ.zA i₂' * A i tOut t'`,
and `∑ t', A i tOut t' * B jj t' t = (A i * B jj) tOut t`. -/
theorem route_one (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (u : Ubig d m' N' I J) (i : I) (jj : J) :
    K1 d m' N' A B ((kbij d m' N' I J).symm (u, (i, jj))) =
      lam d m' N' A B u • (A i * B jj) := by
  rcases u with ⟨i₁, j', i₂', ξ⟩
  ext tOut t
  have hK : K1 d m' N' A B ((kbij d m' N' I J).symm ((i₁, j', i₂', ξ), (i, jj))) =
      TC.krausOf (dec1 d m' N') ξ *
        (((TC.piKraus A (Fin.insertNth (zcSlot ξ.zA) i i₂') ⊗ₖ
              (1 : CMatrix (TBW3Tail d m' N'))) * mid2_1 d m' N') *
          (((TC.piKraus B (Fin.insertNth (zcSlot ξ.alpha) jj j') ⊗ₖ
                (1 : CMatrix (TBW2Tail d m' N'))) * mid1_1 d m' N') *
            ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
              encBranch d m'))) := by
    simp only [K1, kbij_symm_apply, Matrix.mul_assoc]
  rw [hK, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [TBW3Tail.sum_eq, TC.krausOf_apply, dec1_apply, TBW3Tail.t_mk, TBW3Tail.i1_mk,
    TBW3Tail.o1_mk, TBW3Tail.i2_mk, TBW3Tail.raw_mk, TBW3Tail.zslot_mk]
  by_cases hbg : ξ.beta = z0 d N' ∧ ξ.gamma = blank d N'
  · rcases hbg with ⟨hβ, hγ⟩
    have hcoll : ∀ o₂ : Fin (m' + 1) → Fin d, ∀ t₃ : Fin d,
        ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i2₃ : Fin (m' + 1) → Fin d,
          ∑ raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d), ∑ zslot : ZC d N',
            (if ξ.alpha = zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = raw ∧ ξ.i1 = i1 ∧ ξ.o1 = o1 then
              (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂)
             else 0) *
            (((TC.piKraus A (Fin.insertNth (zcSlot ξ.zA) i i₂') ⊗ₖ
                  (1 : CMatrix (TBW3Tail d m' N'))) * mid2_1 d m' N') *
              (((TC.piKraus B (Fin.insertNth (zcSlot ξ.alpha) jj j') ⊗ₖ
                    (1 : CMatrix (TBW2Tail d m' N'))) * mid1_1 d m' N') *
                ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                  encBranch d m'))) (o₂, TBW3Tail.mk t₃ i1 o1 i2₃ raw zslot) t =
        ∑ i2₃ : Fin (m' + 1) → Fin d,
          (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂) *
            ((∑ t' : Fin d,
                crossJ m' A (((t₃, i2₃), o₂), Fin.insertNth (zcSlot ξ.zA) i i₂') t' * B jj t' t) *
              (middleData d N').junkVecZ B ξ.alpha j' *
              progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁) := by
      intro o₂ t₃
      rw [Fintype.sum_eq_single ξ.i1]
      · rw [Fintype.sum_eq_single ξ.o1]
        · refine Finset.sum_congr rfl fun i2₃ _ => ?_
          rw [Fintype.sum_eq_single ξ.gamma]
          · rw [Fintype.sum_eq_single ξ.alpha]
            · rw [if_pos ⟨rfl, hβ, rfl, rfl, rfl⟩]
              congr 1
              have hs := UBRouteOneAux.route_one_stage123 d m' N' A B i₁ j' jj
                (Fin.insertNth (zcSlot ξ.zA) i i₂') o₂
                (TBW3Tail.mk t₃ ξ.i1 ξ.o1 i2₃ ξ.gamma ξ.alpha) t
              simpa [hγ] using hs
            · intro zslot hz
              rw [if_neg (fun h => hz h.1.symm), zero_mul]
          · intro raw hr
            refine Finset.sum_eq_zero fun zslot _ => ?_
            rw [if_neg (fun h => hr h.2.2.1.symm), zero_mul]
        · intro o1 ho
          refine Finset.sum_eq_zero fun i2₃ _ => Finset.sum_eq_zero fun raw _ =>
            Finset.sum_eq_zero fun zslot _ => ?_
          rw [if_neg (fun h => ho h.2.2.2.2.symm), zero_mul]
      · intro i1 hi
        refine Finset.sum_eq_zero fun o1 _ => Finset.sum_eq_zero fun i2₃ _ =>
          Finset.sum_eq_zero fun raw _ => Finset.sum_eq_zero fun zslot _ => ?_
        rw [if_neg (fun h => hi h.2.2.2.1.symm), zero_mul]
    calc ∑ o₂ : Fin (m' + 1) → Fin d, ∑ t₃ : Fin d,
          ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i2₃ : Fin (m' + 1) → Fin d,
            ∑ raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d), ∑ zslot : ZC d N',
              (if ξ.alpha = zslot ∧ ξ.beta = z0 d N' ∧ ξ.gamma = raw ∧ ξ.i1 = i1 ∧ ξ.o1 = o1 then
                (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂)
               else 0) *
              (((TC.piKraus A (Fin.insertNth (zcSlot ξ.zA) i i₂') ⊗ₖ
                    (1 : CMatrix (TBW3Tail d m' N'))) * mid2_1 d m' N') *
                (((TC.piKraus B (Fin.insertNth (zcSlot ξ.alpha) jj j') ⊗ₖ
                      (1 : CMatrix (TBW2Tail d m' N'))) * mid1_1 d m' N') *
                  ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                    encBranch d m'))) (o₂, TBW3Tail.mk t₃ i1 o1 i2₃ raw zslot) t
        = ∑ o₂ : Fin (m' + 1) → Fin d, ∑ t₃ : Fin d, ∑ i2₃ : Fin (m' + 1) → Fin d,
            (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂) *
              ((∑ t' : Fin d,
                  crossJ m' A (((t₃, i2₃), o₂), Fin.insertNth (zcSlot ξ.zA) i i₂') t' * B jj t' t) *
                (middleData d N').junkVecZ B ξ.alpha j' *
                progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁) :=
          Finset.sum_congr rfl fun o₂ _ => Finset.sum_congr rfl fun t₃ _ => hcoll o₂ t₃
      _ = ∑ t' : Fin d,
            (∑ q : (Fin d × (Fin (m' + 1) → Fin d)) × (Fin (m' + 1) → Fin d),
              (bellData d m').decoder (tOut, ξ.zA) q *
                ((((bellData d m').sqrtGram ⊗ₖ
                    (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
                  (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ)) *
                  (bellData d m').progT A)
                  (q, Fin.insertNth (zcSlot ξ.zA) i i₂') t') *
              B jj t' t *
              (middleData d N').junkVecZ B ξ.alpha j' *
              progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          have hswap : ∀ o₂ : Fin (m' + 1) → Fin d, ∀ t₃ : Fin d,
              ∑ i2₃ : Fin (m' + 1) → Fin d, ∑ t' : Fin d,
                (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂) *
                  (crossJ m' A (((t₃, i2₃), o₂), Fin.insertNth (zcSlot ξ.zA) i i₂') t' *
                    B jj t' t * (middleData d N').junkVecZ B ξ.alpha j' *
                    progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁) =
              ∑ t' : Fin d, ∑ i2₃ : Fin (m' + 1) → Fin d,
                (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂) *
                  (crossJ m' A (((t₃, i2₃), o₂), Fin.insertNth (zcSlot ξ.zA) i i₂') t' *
                    B jj t' t * (middleData d N').junkVecZ B ξ.alpha j' *
                    progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁) :=
            fun o₂ t₃ => Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_congr rfl fun o₂ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          have hrhs : ∑ q : (Fin d × (Fin (m' + 1) → Fin d)) × (Fin (m' + 1) → Fin d),
              (bellData d m').decoder (tOut, ξ.zA) q *
                ((((bellData d m').sqrtGram ⊗ₖ
                    (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
                  (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ)) *
                  (bellData d m').progT A)
                  (q, Fin.insertNth (zcSlot ξ.zA) i i₂') t' *
                B jj t' t *
                (middleData d N').junkVecZ B ξ.alpha j' *
                progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁ =
              ∑ o₂ : Fin (m' + 1) → Fin d, ∑ t₃ : Fin d, ∑ i2₃ : Fin (m' + 1) → Fin d,
                (bellData d m').decoder (tOut, ξ.zA) ((t₃, i2₃), o₂) *
                  ((((bellData d m').sqrtGram ⊗ₖ
                      (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
                    (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ)) *
                    (bellData d m').progT A)
                    (((t₃, i2₃), o₂), Fin.insertNth (zcSlot ξ.zA) i i₂') t' *
                  B jj t' t *
                  (middleData d N').junkVecZ B ξ.alpha j' *
                  progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁ := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_congr rfl fun t₃ _ => Finset.sum_comm, Finset.sum_comm]
          rw [hrhs]
          refine Finset.sum_congr rfl fun o₂ _ => Finset.sum_congr rfl fun t₃ _ =>
            Finset.sum_congr rfl fun i2₃ _ => ?_
          simp only [crossJ, crossT]
          ring
      _ = ∑ t' : Fin d,
            ((bellData d m').junkVecZ A ξ.zA i₂' * A i tOut t') *
              B jj t' t *
              (middleData d N').junkVecZ B ξ.alpha j' *
              progCalls (bellData d m').rt A ξ.i1 ξ.o1 i₁ := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [UBRouteOneAux.upper_port_slice (bellData d m') A tOut ξ.zA i i₂' t']
      _ = (lam d m' N' A B (i₁, j', i₂', ξ) • (A i * B jj)) tOut t := by
          rw [Matrix.smul_apply, smul_eq_mul, lam_apply, if_pos ⟨hβ, hγ⟩, Matrix.mul_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          ring
  · rw [Matrix.smul_apply, smul_eq_mul, lam_apply, if_neg hbg, zero_mul]
    refine Finset.sum_eq_zero fun o₂ _ => Finset.sum_eq_zero fun t₃ _ =>
      Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun o1 _ =>
      Finset.sum_eq_zero fun i2₃ _ => Finset.sum_eq_zero fun raw _ =>
      Finset.sum_eq_zero fun zslot _ => ?_
    by_cases hβ : ξ.beta = z0 d N'
    · have hγ : ξ.gamma ≠ blank d N' := fun h => hbg ⟨hβ, h⟩
      by_cases hraw : raw = blank d N'
      · have hne : ξ.gamma ≠ raw := hraw.symm ▸ hγ
        simp [hne]
      · by_cases hz : ξ.alpha = zslot
        · refine mul_eq_zero_of_right _ ?_
          have hs := UBRouteOneAux.route_one_stage123 d m' N' A B i₁ j' jj
            (Fin.insertNth (zcSlot ξ.zA) i i₂') o₂
            (TBW3Tail.mk t₃ i1 o1 i2₃ raw ξ.alpha) t
          simp only [TBW3Tail.raw_mk, TBW3Tail.zslot_mk, if_neg hraw] at hs
          rw [show TBW3Tail.mk t₃ i1 o1 i2₃ raw zslot =
            TBW3Tail.mk t₃ i1 o1 i2₃ raw ξ.alpha by rw [hz]]
          exact hs
        · simp [hz]
    · simp [hβ]

/-- **Route 1, projected** (UB plan §2.9 (R1), module 25 `proj_route_one`): projecting branch
`c = 1` onto `lam` recovers `A i * B jj` exactly. -/
theorem proj_route_one (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    (i : I) (jj : J) :
    ∑ u : Ubig d m' N' I J,
        star (lam d m' N' A B u) • K1 d m' N' A B ((kbij d m' N' I J).symm (u, (i, jj))) =
      A i * B jj := by
  have h1 : ∑ u : Ubig d m' N' I J,
      star (lam d m' N' A B u) * lam d m' N' A B u = 1 := by
    have h2 : ∀ u : Ubig d m' N' I J,
        star (lam d m' N' A B u) * lam d m' N' A B u =
          ((‖lam d m' N' A B u‖ ^ 2 : ℝ) : ℂ) :=
      fun u => by rw [Complex.ofReal_pow, ← starRingEnd_apply, Complex.conj_mul']
    rw [Finset.sum_congr rfl fun u _ => h2 u, ← Complex.ofReal_sum,
      lam_norm d m' N' A B hA hB, Complex.ofReal_one]
  simp_rw [route_one, smul_smul, ← Finset.sum_smul, h1, one_smul]

end

end Indefinite.UB
