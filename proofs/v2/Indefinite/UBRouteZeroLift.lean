import Indefinite.UBRouteZeroLiftA

/-!
# Three-batch circuit, route 0: lifted Stinespring, filler and `α` contractions (`UBRouteZeroLift`)

Upper-bound track, wave 3.  The external register wrappers (`R0ExtA1`, `R0ExtA2`, `R0Ext`) and
lifted stage operators (`r0Bot`, `r0Top`, `r0Mid`, `r0ExpectSlice`) live in `UBRouteZeroLiftA`,
imported here; consumers (`UBRouteZero`, and through it `UBThreeBatchTheorem`) import this file
only.

**Paper.**
* Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`, Figure
  `batches`): on control `|0⟩`, the circuit applies `T | p(X₁) T_B | J | U_B p(D) U_A f(X₂)`.
  Projecting onto the same unused state as the lower route leaves `V_B M` (`eq:upper-M`).
* Appendix G.1 (`sections/decoder.tex`, `app:ports`, eq. `port-projection`):
  `Λ_B† U_B Y T_B = V_B E_B[√G_B Y]` for `Y` acting on the target, the retained `B` halves and
  external registers.
* Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): "Equation (`port-projection`) for the
  middle batch leaves `V_B` times `E_B[√G_B p(D) (W₂ f(X₂) J₂)(T₁† p(X₁) T₁)]`."

**Plan.**  Tier C outline, Part 5.5, row `UBRouteZeroLift` ("`stine_route_zero`, filler
and `α` contractions"; imports `UBThreeBatchCircuit`, `UBTwoProgInst`) and Part 5.13 (`UBRouteZero`
is split into `UBRouteZeroLift` and `UBRouteZero`).  Source plan upper-bound outline: §1.2
(S9, C2, C3), §2.9 ((K), (R2) steps 1–2, FLAG-8, FLAG-9, FLAG-21) and §5.2 module 26
(`stine_route_zero`, `contract_fillers`, `contract_alpha`).
Consumer: `UBRouteZero` (and through it `UBThreeBatchTheorem`).

## Conventions

* This module does not import `UBRouteOne` (the DAG keeps route 1 and route 0 parallel until
  `UBThreeBatchTheorem`), so no top-level name here duplicates `UBRouteOne`'s `Ubig`, `kbij`,
  `lam`.  The full projection sum in `contract_fillers` and `route_zero_after_alpha` writes the
  explicit 4-tuple type, `Fin.insertNth` and projection weight, which agree definitionally with
  `UBRouteOne.Ubig`, `(UBRouteOne.kbij …).symm` and `UBRouteOne.lam` when both modules are
  imported in `UBThreeBatchTheorem`.
* All statements hold for every `d ≥ 1` (`[NeZero d]`) and every `m', N' : ℕ`.  `stine_route_zero`
  and `contract_fillers` need no completeness hypothesis; `contract_alpha` and
  `route_zero_after_alpha` assume completeness of `B` only (needed by `PortData.port_projection`).

## Contents

* Stage helpers `UBRouteZeroLiftAux.route_zero_stage12`, `route_zero_stage123`;
* **`stine_route_zero`**: lifted Stinespring form of `K0` at permuted environments;
* **`contract_fillers`**: collapsing `(β, γ)` to `(z0, blank)` in the route-0 projection sum;
* **`contract_alpha`**: contracting `(α, j')` against `λ_B` via `PortData.port_projection`;
* **`route_zero_after_alpha`**: combined entry point for `UBRouteZero.proj_route_zero`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Stage-by-stage helpers for route 0 -/

namespace UBRouteZeroLiftAux

/-- Stages 1–2 of route `0`: `enc`, first `A` batch, `mid₁` (`c = 0`), and `B` batch apply
`r0Bot = p(X₁) T₁` and append the called `B` program `progCalls rt_B B`.

Proof sketch.  Expand the matrix product over `TBB1 d m'` using `batchB_mul_mid1_0_apply` and
`batchA1_mul_encBranch_apply`.  Swap `∑ xB` outside the `TBB1 d m'` sum, reindex `TBB1 d m'` to
`AReg0 d m'` via `UBThreeBatchCircuitAux.b1ToA0`, and recognize the inner sum over `q₁ : AReg0 d m'`
as `r0Bot d m' N' A ((w2.t, w2.iB), R0ExtA1.mk w2.i1 w2.o1 i₁) (t, xB)` (`r0Bot_apply`,
`r0BotRaw_apply`). -/
theorem route_zero_stage12 (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j : Fin (N' + 1) → J)
    (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N') (t : Fin d) :
    (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
        ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
          encBranch d m')) (oB, w2) t =
      ∑ xB : Fin (N' + 1) → Fin d,
        r0Bot d m' N' A ((w2.t, w2.iB), R0ExtA1.mk w2.i1 w2.o1 i₁) (t, xB) *
          progCalls (middleData d N').rt B xB oB j := by
  rw [Matrix.mul_apply]
  calc ∑ b : TBB1 d m',
          ((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') (oB, w2) b *
            ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
              encBranch d m') b t
      = ∑ b : TBB1 d m', ∑ xB : Fin (N' + 1) → Fin d,
          pXacc d m' N' (((w2.t, w2.i1), w2.o1), w2.iB) (UBThreeBatchCircuitAux.b1ToA0 d m' b, xB) *
            progCalls (middleData d N').rt B xB oB j *
            crossT m' A (UBThreeBatchCircuitAux.b1ToA0 d m' b, i₁) t := by
        refine Finset.sum_congr rfl fun ⟨o₁, ⟨t', x₁⟩⟩ _ => ?_
        rw [batchB_mul_mid1_0_apply, batchA1_mul_encBranch_apply, Finset.sum_mul]
        rfl
    _ = ∑ xB : Fin (N' + 1) → Fin d, ∑ b : TBB1 d m',
          pXacc d m' N' (((w2.t, w2.i1), w2.o1), w2.iB) (UBThreeBatchCircuitAux.b1ToA0 d m' b, xB) *
            crossT m' A (UBThreeBatchCircuitAux.b1ToA0 d m' b, i₁) t *
            progCalls (middleData d N').rt B xB oB j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun xB _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ xB : Fin (N' + 1) → Fin d,
          r0Bot d m' N' A ((w2.t, w2.iB), R0ExtA1.mk w2.i1 w2.o1 i₁) (t, xB) *
            progCalls (middleData d N').rt B xB oB j := by
        refine Finset.sum_congr rfl fun xB _ => ?_
        rw [r0Bot_apply, R0ExtA1.i1_mk, R0ExtA1.o1_mk, R0ExtA1.e1_mk, r0BotRaw_apply, Finset.sum_mul]
        exact Fintype.sum_equiv (UBThreeBatchCircuitAux.b1ToA0 d m') _ _ (fun _ => rfl)

/-- Stages 1–3 of route `0`: adding `mid₂` (`c = 0`) and the second `A` batch enforces
`w3.zslot = z0 d N'`, routes `(ℐ^B, O^B)` into `w3.raw`, leaves `(ℐ¹, O¹)` untouched, and applies
`crossJ` to the target.

Proof sketch.  Expand the matrix product over `TBB2 d m' N'` (`Fintype.sum_prod_type`,
`TBW2Tail.sum_eq`) using `batchA2_mul_mid2_0_apply` and `route_zero_stage12`.  If
`w3.zslot ≠ z0 d N'`, every term vanishes; otherwise `w2.i1`, `w2.o1`, `w2.iB` and `oB` collapse to
`w3.i1`, `w3.o1`, `w3.raw.1` and `w3.raw.2`, leaving only the sum over `t₂ = w2.t : Fin d`. -/
theorem route_zero_stage123 (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j : Fin (N' + 1) → J) (i₂ : Fin (m' + 1) → I)
    (o₂ : Fin (m' + 1) → Fin d) (w3 : TBW3Tail d m' N') (t : Fin d) :
    (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') *
        (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
          ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
            encBranch d m'))) (o₂, w3) t =
      if w3.zslot = z0 d N' then
        ∑ t₂ : Fin d,
          crossJ m' A (((w3.t, w3.i2), o₂), i₂) t₂ *
            ∑ xB : Fin (N' + 1) → Fin d,
              r0Bot d m' N' A ((t₂, w3.raw.1), R0ExtA1.mk w3.i1 w3.o1 i₁) (t, xB) *
                progCalls (middleData d N').rt B xB w3.raw.2 j
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrew : ∀ (oB : Fin (N' + 1) → Fin d) (w2 : TBW2Tail d m' N'),
      ((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') (o₂, w3) (oB, w2) *
        (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
          ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
            encBranch d m')) (oB, w2) t =
      (if w3.i1 = w2.i1 ∧ w3.o1 = w2.o1 ∧ w3.raw = (w2.iB, oB) ∧ w3.zslot = z0 d N' then
        crossJ m' A (((w3.t, w3.i2), o₂), i₂) w2.t
      else 0) *
        ∑ xB : Fin (N' + 1) → Fin d,
          r0Bot d m' N' A ((w2.t, w2.iB), R0ExtA1.mk w2.i1 w2.o1 i₁) (t, xB) *
            progCalls (middleData d N').rt B xB oB j := by
    intro oB w2
    rw [batchA2_mul_mid2_0_apply, route_zero_stage12]
  simp_rw [hrew]
  by_cases hz : w3.zslot = z0 d N'
  · simp only [hz, if_true, and_true]
    rw [Fintype.sum_eq_single w3.raw.2]
    · rw [TBW2Tail.sum_eq]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Fintype.sum_eq_single w3.i1]
      · rw [Fintype.sum_eq_single w3.o1]
        · rw [Fintype.sum_eq_single w3.raw.1]
          · simp
          · intro iB hiB
            have hne : w3.raw ≠ (iB, w3.raw.2) := fun h => hiB (congrArg Prod.fst h).symm
            simp [hne]
        · intro o1 ho1
          refine Finset.sum_eq_zero fun iB _ => ?_
          simp [Ne.symm ho1]
      · intro i1 hi1
        refine Finset.sum_eq_zero fun o1 _ => Finset.sum_eq_zero fun iB _ => ?_
        simp [Ne.symm hi1]
    · intro oB hoB
      refine Finset.sum_eq_zero fun w2 _ => ?_
      have hne : w3.raw ≠ (w2.iB, oB) := fun h => hoB (congrArg Prod.snd h).symm
      simp [hne]
  · simp only [hz, if_false, and_false, zero_mul, Finset.sum_const_zero]

end UBRouteZeroLiftAux

/-! ### Lifted Stinespring, filler and `α` contractions (UB plan §2.9 (R2), module 26) -/

/-- **Lifted Stinespring of route `0`** (UB plan §2.9 (R2), module 26 `stine_route_zero`):
at permuted environments `j = insertNth (zcSlot ξ.alpha) jj j'` and
`i₂ = insertNth (zcSlot ξ.zA) i i₂'`, branch `c = 0` vanishes unless `ξ.beta = z0` and
`ξ.gamma = blank`, in which case it equals the corresponding entry of
`(U_B^ℰ ⊗ 1) · progLift J r0Mid · (T_B ⊗ 1)`.  No completeness of `A` or `B` is needed.

Proof sketch.  Reassociate `K0` into `TC.krausOf (dec0 d m' N') ξ * (stage3 * (stage2 * stage1))`
and expand entry `(t'', t)` over `TBB3 d m' N'` (`Fintype.sum_prod_type`, `TBW3Tail.sum_eq`) using
`dec0_apply` and `UBRouteZeroLiftAux.route_zero_stage123`.  The conditions `ξ.beta = w3.zslot` and
`w3.zslot = z0` force `ξ.beta = z0`, and `dec0_apply` forces `ξ.gamma = blank`; outside
`ξ.beta = z0 ∧ ξ.gamma = blank` every term vanishes.  Inside, `w3.zslot`, `w3.i1` and `w3.o1`
collapse to `z0`, `ξ.i1` and `ξ.o1`; reorder sums over `(t', xB', oB)`, `xB`, `(t₂, xB₁)` and
`q₂ = ((w3.t, w3.i2), o₂)`, recognizing `r0TopRaw_apply` (`r0Top_apply`), `r0Mid_apply`, and then
`PortData.decoderEnv_apply` together with `progLift_apply` and `PortData.progT_apply` (matching
the matrix product on the RHS). -/
theorem stine_route_zero (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (i₁ : Fin (m' + 1) → I) (j' : Fin N' → J) (i₂' : Fin m' → I) (ξ : TBJunk d m' N')
    (i : I) (jj : J) (t'' t : Fin d) :
    K0 d m' N' A B
        (i₁, Fin.insertNth (zcSlot ξ.alpha) jj j',
          Fin.insertNth (zcSlot ξ.zA) i i₂', ξ) t'' t =
      if ξ.beta = z0 d N' ∧ ξ.gamma = blank d N' then
        (((middleData d N').decoderEnv J ⊗ₖ (1 : CMatrix (R0Ext d m' I))) *
            progLift J (r0Mid d m' N' A) *
            ((middleData d N').progT B ⊗ₖ (1 : CMatrix Unit)))
          (((t'', ξ.alpha), (jj, j')),
            (R0ExtA2.mk ξ.zA i i₂', R0ExtA1.mk ξ.i1 ξ.o1 i₁))
          (t, ())
      else 0 := by
  let j : Fin (N' + 1) → J := Fin.insertNth (zcSlot ξ.alpha) jj j'
  let i₂ : Fin (m' + 1) → I := Fin.insertNth (zcSlot ξ.zA) i i₂'
  let a2 : R0ExtA2 d m' I := R0ExtA2.mk ξ.zA i i₂'
  let a1 : R0ExtA1 d m' I := R0ExtA1.mk ξ.i1 ξ.o1 i₁
  have hK0 : K0 d m' N' A B (i₁, j, i₂, ξ) t'' t =
      ∑ o₂ : Fin (m' + 1) → Fin d, ∑ w3 : TBW3Tail d m' N',
        dec0 d m' N' (t'', ξ) (o₂, w3) *
          (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') *
            (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
              ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                encBranch d m'))) (o₂, w3) t := by
    have hassoc : K0 d m' N' A B (i₁, j, i₂, ξ) =
        TC.krausOf (dec0 d m' N') ξ *
          (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') *
            (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
              ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                encBranch d m'))) := by
      simp only [K0, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [TC.krausOf_apply]
  rw [hK0]
  by_cases hbg : ξ.beta = z0 d N' ∧ ξ.gamma = blank d N'
  · rcases hbg with ⟨hb, hg⟩
    rw [if_pos ⟨hb, hg⟩]
    -- Compute LHS into canonical nested sum
    have hL :
        ∑ o₂ : Fin (m' + 1) → Fin d, ∑ w3 : TBW3Tail d m' N',
          dec0 d m' N' (t'', ξ) (o₂, w3) *
            (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') *
              (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
                ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                  encBranch d m'))) (o₂, w3) t =
        ∑ q₂ : AReg0 d m', ∑ xB₁ : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
          ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
          ∑ t₂ : Fin d, ∑ xB : Fin (N' + 1) → Fin d,
            (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
              dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁) *
              crossJ m' A (q₂, i₂) t₂ *
              r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
              progCalls (middleData d N').rt B xB oB j := by
      calc ∑ o₂ : Fin (m' + 1) → Fin d, ∑ w3 : TBW3Tail d m' N',
              dec0 d m' N' (t'', ξ) (o₂, w3) *
                (((TC.piKraus A i₂ ⊗ₖ (1 : CMatrix (TBW3Tail d m' N'))) * mid2_0 d m' N') *
                  (((TC.piKraus B j ⊗ₖ (1 : CMatrix (TBW2Tail d m' N'))) * mid1_0 d m' N') *
                    ((TC.piKraus A i₁ ⊗ₖ (1 : CMatrix (Fin d × (Fin (m' + 1) → Fin d)))) *
                      encBranch d m'))) (o₂, w3) t
          = ∑ o₂ : Fin (m' + 1) → Fin d, ∑ t₃ : Fin d, ∑ i₂v : Fin (m' + 1) → Fin d,
              ∑ xB₁ : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
              (∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
                (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                  dec0Core d m' N' ((t', ξ.zA), xB') (((t₃, i₂v), o₂), xB₁)) *
              (∑ t₂ : Fin d,
                crossJ m' A (((t₃, i₂v), o₂), i₂) t₂ *
                  ∑ xB : Fin (N' + 1) → Fin d,
                    r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                      progCalls (middleData d N').rt B xB oB j) := by
            refine Finset.sum_congr rfl fun o₂ _ => ?_
            rw [TBW3Tail.sum_eq]
            simp_rw [dec0_apply, UBRouteZeroLiftAux.route_zero_stage123]
            have hcol : ∀ (t₃ : Fin d),
                ∑ i1v : Fin (m' + 1) → Fin d, ∑ o1v : Fin (m' + 1) → Fin d,
                  ∑ i₂v : Fin (m' + 1) → Fin d,
                  ∑ raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d), ∑ zs : ZC d N',
                  (if ξ.beta = zs ∧ ξ.gamma = blank d N' ∧ ξ.i1 = i1v ∧ ξ.o1 = o1v then
                    ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
                      (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), raw.2) *
                        dec0Core d m' N' ((t', ξ.zA), xB') (((t₃, i₂v), o₂), raw.1)
                  else 0) *
                  (if zs = z0 d N' then
                    ∑ t₂ : Fin d,
                      crossJ m' A (((t₃, i₂v), o₂), i₂) t₂ *
                        ∑ xB : Fin (N' + 1) → Fin d,
                          r0Bot d m' N' A ((t₂, raw.1), R0ExtA1.mk i1v o1v i₁) (t, xB) *
                            progCalls (middleData d N').rt B xB raw.2 j
                  else 0) =
                ∑ i₂v : Fin (m' + 1) → Fin d,
                  ∑ xB₁ : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
                  (∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
                    (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                      dec0Core d m' N' ((t', ξ.zA), xB') (((t₃, i₂v), o₂), xB₁)) *
                  (∑ t₂ : Fin d,
                    crossJ m' A (((t₃, i₂v), o₂), i₂) t₂ *
                      ∑ xB : Fin (N' + 1) → Fin d,
                        r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                          progCalls (middleData d N').rt B xB oB j) := by
              intro t₃
              rw [Fintype.sum_eq_single ξ.i1]
              · rw [Fintype.sum_eq_single ξ.o1]
                · refine Finset.sum_congr rfl fun i₂v _ => ?_
                  rw [Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl; intro xB₁ _
                  apply Finset.sum_congr rfl; intro oB _
                  rw [Fintype.sum_eq_single (z0 d N')]
                  · simp [hb, hg, a1]
                  · intro zs hzs
                    simp [hzs]
                · intro o1v ho1v
                  refine Finset.sum_eq_zero fun i₂v _ => Finset.sum_eq_zero fun raw _ =>
                    Finset.sum_eq_zero fun zs _ => ?_
                  simp [Ne.symm ho1v]
              · intro i1v hi1v
                refine Finset.sum_eq_zero fun o1v _ => Finset.sum_eq_zero fun i₂v _ =>
                  Finset.sum_eq_zero fun raw _ => Finset.sum_eq_zero fun zs _ => ?_
                simp [Ne.symm hi1v]
            exact Finset.sum_congr rfl fun t₃ _ => hcol t₃
        _ = ∑ q₂ : AReg0 d m', ∑ xB₁ : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
              (∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
                (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                  dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁)) *
              (∑ t₂ : Fin d,
                crossJ m' A (q₂, i₂) t₂ *
                  ∑ xB : Fin (N' + 1) → Fin d,
                    r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                      progCalls (middleData d N').rt B xB oB j) := by
            rw [Finset.sum_comm]
            calc ∑ t₃ : Fin d, ∑ o₂ : Fin (m' + 1) → Fin d, ∑ i₂v : Fin (m' + 1) → Fin d, _
                = ∑ t₃ : Fin d, ∑ i₂v : Fin (m' + 1) → Fin d, ∑ o₂ : Fin (m' + 1) → Fin d, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ q₂ : AReg0 d m', _ := by
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        _ = _ := by
            apply Finset.sum_congr rfl; intro q₂ _
            apply Finset.sum_congr rfl; intro xB₁ _
            apply Finset.sum_congr rfl; intro oB _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xB' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xB _ => by ring
    -- Compute RHS into the same nested sum
    have hR :
        (((middleData d N').decoderEnv J ⊗ₖ (1 : CMatrix (R0Ext d m' I))) *
            progLift J (r0Mid d m' N' A) *
            ((middleData d N').progT B ⊗ₖ (1 : CMatrix Unit)))
          (((t'', ξ.alpha), (jj, j')), (a2, a1)) (t, ()) =
        ∑ q₂ : AReg0 d m', ∑ xB₁ : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
          ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d,
          ∑ t₂ : Fin d, ∑ xB : Fin (N' + 1) → Fin d,
            (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
              dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁) *
              crossJ m' A (q₂, i₂) t₂ *
              r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
              progCalls (middleData d N').rt B xB oB j := by
      have hmid_step : ∀ (t' : Fin d) (xB' oB : Fin (N' + 1) → Fin d) (eB : Fin (N' + 1) → J),
          (progLift J (r0Mid d m' N' A) *
              ((middleData d N').progT B ⊗ₖ (1 : CMatrix Unit)))
            ((((t', xB'), oB), eB), (a2, a1)) (t, ()) =
          ∑ xB : Fin (N' + 1) → Fin d,
            r0Mid d m' N' A ((t', xB'), (a2, a1)) ((t, xB), ()) *
              progCalls (middleData d N').rt B xB oB eB := by
        intro t' xB' oB eB
        rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_mul_kron_one, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Fintype.sum_eq_single t]
        · refine Finset.sum_congr rfl fun xB _ => ?_
          rw [Fintype.sum_eq_single oB]
          · rw [Fintype.sum_eq_single eB]
            · simp [progLift_apply, PortData.progT_apply]
            · intro e he
              simp [progLift_apply, Ne.symm he]
          · intro o ho
            refine Finset.sum_eq_zero fun e _ => ?_
            simp [progLift_apply, Ne.symm ho]
        · intro t₀ ht₀
          refine Finset.sum_eq_zero fun xB _ => Finset.sum_eq_zero fun o _ =>
            Finset.sum_eq_zero fun e _ => ?_
          simp [PortData.progT_apply, ht₀]
      rw [Matrix.mul_assoc, Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      calc ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
              ∑ eB : Fin (N' + 1) → J,
              (middleData d N').decoderEnv J ((t'', ξ.alpha), (jj, j')) (((t', xB'), oB), eB) *
                (progLift J (r0Mid d m' N' A) *
                  ((middleData d N').progT B ⊗ₖ (1 : CMatrix Unit)))
                  ((((t', xB'), oB), eB), (a2, a1)) (t, ())
          = ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
              (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                ∑ xB : Fin (N' + 1) → Fin d,
                  r0Mid d m' N' A ((t', xB'), (a2, a1)) ((t, xB), ()) *
                    progCalls (middleData d N').rt B xB oB j := by
            apply Finset.sum_congr rfl; intro t' _
            apply Finset.sum_congr rfl; intro xB' _
            apply Finset.sum_congr rfl; intro oB _
            rw [Fintype.sum_eq_single j]
            · rw [PortData.decoderEnv_apply, if_pos rfl, hmid_step]
            · intro eB heB
              rw [PortData.decoderEnv_apply, if_neg (Ne.symm heB), zero_mul]
        _ = ∑ t' : Fin d, ∑ xB' : Fin (N' + 1) → Fin d, ∑ oB : Fin (N' + 1) → Fin d,
              ∑ xB : Fin (N' + 1) → Fin d, ∑ t₂ : Fin d, ∑ xB₁ : Fin (N' + 1) → Fin d,
              ∑ q₂ : AReg0 d m',
                (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                  dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁) *
                  crossJ m' A (q₂, i₂) t₂ *
                  r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                  progCalls (middleData d N').rt B xB oB j := by
            apply Finset.sum_congr rfl; intro t' _
            apply Finset.sum_congr rfl; intro xB' _
            apply Finset.sum_congr rfl; intro oB _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro xB _
            rw [r0Mid_apply, Fintype.sum_prod_type]
            simp_rw [r0Top_apply, a2, R0ExtA2.zA_mk, R0ExtA2.i_mk, R0ExtA2.e2'_mk, r0TopRaw_apply,
              Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₂ _
            apply Finset.sum_congr rfl; intro xB₁ _
            apply Finset.sum_congr rfl; intro q₂ _
            change (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                (dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁) *
                  crossJ m' A (q₂, i₂) t₂ *
                  r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                  progCalls (middleData d N').rt B xB oB j) = _
            ring
        _ = _ := by
            let f : Fin d → (Fin (N' + 1) → Fin d) → (Fin (N' + 1) → Fin d) →
                (Fin (N' + 1) → Fin d) → Fin d → (Fin (N' + 1) → Fin d) → AReg0 d m' → ℂ :=
              fun t' xB' oB xB t₂ xB₁ q₂ =>
                (middleData d N').decoder (t'', ξ.alpha) ((t', xB'), oB) *
                  dec0Core d m' N' ((t', ξ.zA), xB') (q₂, xB₁) *
                  crossJ m' A (q₂, i₂) t₂ *
                  r0Bot d m' N' A ((t₂, xB₁), a1) (t, xB) *
                  progCalls (middleData d N').rt B xB oB j
            show (∑ t', ∑ xB', ∑ oB, ∑ xB, ∑ t₂, ∑ xB₁, ∑ q₂, f t' xB' oB xB t₂ xB₁ q₂) =
              ∑ q₂, ∑ xB₁, ∑ oB, ∑ t', ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
            trans ∑ oB, ∑ t', ∑ xB', ∑ t₂, ∑ xB₁, ∑ q₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
            · trans ∑ t', ∑ oB, ∑ xB', ∑ t₂, ∑ xB₁, ∑ q₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
              · refine Finset.sum_congr rfl fun t' _ => ?_
                trans ∑ xB', ∑ oB, ∑ t₂, ∑ xB₁, ∑ q₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                · apply Finset.sum_congr rfl; intro xB' _
                  apply Finset.sum_congr rfl; intro oB _
                  trans ∑ t₂, ∑ xB, ∑ xB₁, ∑ q₂, f t' xB' oB xB t₂ xB₁ q₂
                  · exact Finset.sum_comm
                  refine Finset.sum_congr rfl fun t₂ _ => ?_
                  trans ∑ xB₁, ∑ xB, ∑ q₂, f t' xB' oB xB t₂ xB₁ q₂
                  · exact Finset.sum_comm
                  refine Finset.sum_congr rfl fun xB₁ _ => Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
            · trans ∑ oB, ∑ t', ∑ xB', ∑ xB₁, ∑ q₂, ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
              · apply Finset.sum_congr rfl; intro oB _
                apply Finset.sum_congr rfl; intro t' _
                apply Finset.sum_congr rfl; intro xB' _
                trans ∑ xB₁, ∑ t₂, ∑ q₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                · exact Finset.sum_comm
                refine Finset.sum_congr rfl fun xB₁ _ => Finset.sum_comm
              trans ∑ oB, ∑ xB₁, ∑ q₂, ∑ t', ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
              · refine Finset.sum_congr rfl fun oB _ => ?_
                trans ∑ t', ∑ xB₁, ∑ q₂, ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                · refine Finset.sum_congr rfl fun t' _ => ?_
                  trans ∑ xB₁, ∑ xB', ∑ q₂, ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                  · exact Finset.sum_comm
                  refine Finset.sum_congr rfl fun xB₁ _ => Finset.sum_comm
                trans ∑ xB₁, ∑ t', ∑ q₂, ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                · exact Finset.sum_comm
                refine Finset.sum_congr rfl fun xB₁ _ => Finset.sum_comm
              trans ∑ xB₁, ∑ q₂, ∑ oB, ∑ t', ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
              · trans ∑ xB₁, ∑ oB, ∑ q₂, ∑ t', ∑ xB', ∑ t₂, ∑ xB, f t' xB' oB xB t₂ xB₁ q₂
                · exact Finset.sum_comm
                refine Finset.sum_congr rfl fun xB₁ _ => Finset.sum_comm
              exact Finset.sum_comm
    exact hL.trans hR.symm
  · rw [if_neg hbg]
    refine Finset.sum_eq_zero fun o₂ _ => Finset.sum_eq_zero fun w3 _ => ?_
    rw [dec0_apply, UBRouteZeroLiftAux.route_zero_stage123]
    by_cases hz : w3.zslot = z0 d N'
    · have hne : ¬ (ξ.beta = w3.zslot ∧ ξ.gamma = blank d N' ∧ ξ.i1 = w3.i1 ∧ ξ.o1 = w3.o1) := by
        rintro ⟨hb, hg, _, _⟩
        exact hbg ⟨hb.trans hz, hg⟩
      simp [hne]
    · simp [hz]

/-- **Filler contraction** (UB plan §2.9 (R2) step 1, module 26 `contract_fillers`): in the
route-0 projection sum, the indicator `[β = z0][γ = blank]` of the projection weight collapses
`β` to `z0 d N'` and `γ` to `blank d N'`, factoring out `(progCalls¹ · λ_A)*` and isolating the
inner sum over `(α, j')` against `λ_B*`.  No completeness of `A` or `B` is needed.

Proof sketch.  Expand the sum over `(Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk`
with `Fintype.sum_prod_type` and `TBJunk.sum_eq`.  Collapse the `β` and `γ` sums to `z0 d N'` and
`blank d N'` via `Fintype.sum_eq_single`.  Rewrite `star (a * b * c) = (star a * star b) * star c`,
reorder the sums so `α` and `j'` are innermost, and factor `(star a * star b)` out using
`smul_smul` and `Finset.smul_sum`. -/
theorem contract_fillers (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (i : I) (jj : J) :
    ∑ u : (Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N',
        star (if u.2.2.2.beta = z0 d N' ∧ u.2.2.2.gamma = blank d N' then
          progCalls (bellData d m').rt A u.2.2.2.i1 u.2.2.2.o1 u.1 *
            (bellData d m').junkVecZ A u.2.2.2.zA u.2.2.1 *
            (middleData d N').junkVecZ B u.2.2.2.alpha u.2.1
        else 0) •
        K0 d m' N' A B
          (u.1, Fin.insertNth (zcSlot u.2.2.2.alpha) jj u.2.1,
            Fin.insertNth (zcSlot u.2.2.2.zA) i u.2.2.1, u.2.2.2) =
      ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
        ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
          (star (progCalls (bellData d m').rt A i1 o1 i₁) *
            star ((bellData d m').junkVecZ A zA i₂')) •
          ∑ α : ZC d N', ∑ j' : Fin N' → J,
            star ((middleData d N').junkVecZ B α j') •
            K0 d m' N' A B
              (i₁, Fin.insertNth (zcSlot α) jj j', Fin.insertNth (zcSlot zA) i i₂',
                TBJunk.mk zA α (z0 d N') (blank d N') i1 o1) := by
  let term : (Fin (m' + 1) → I) → (Fin N' → J) → (Fin m' → I) → ZC d m' → ZC d N' →
      (Fin (m' + 1) → Fin d) → (Fin (m' + 1) → Fin d) → CMatrix (Fin d) :=
    fun i₁ j' i₂' zA α i1 o1 =>
      (star (progCalls (bellData d m').rt A i1 o1 i₁) *
        star ((bellData d m').junkVecZ A zA i₂')) •
        (star ((middleData d N').junkVecZ B α j') •
          K0 d m' N' A B
            (i₁, Fin.insertNth (zcSlot α) jj j', Fin.insertNth (zcSlot zA) i i₂',
              TBJunk.mk zA α (z0 d N') (blank d N') i1 o1))
  have h1 :
      ∑ u : (Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N',
          star (if u.2.2.2.beta = z0 d N' ∧ u.2.2.2.gamma = blank d N' then
            progCalls (bellData d m').rt A u.2.2.2.i1 u.2.2.2.o1 u.1 *
              (bellData d m').junkVecZ A u.2.2.2.zA u.2.2.1 *
              (middleData d N').junkVecZ B u.2.2.2.alpha u.2.1
          else 0) •
          K0 d m' N' A B
            (u.1, Fin.insertNth (zcSlot u.2.2.2.alpha) jj u.2.1,
              Fin.insertNth (zcSlot u.2.2.2.zA) i u.2.2.1, u.2.2.2) =
        ∑ i₁ : Fin (m' + 1) → I, ∑ j' : Fin N' → J, ∑ i₂' : Fin m' → I,
          ∑ zA : ZC d m', ∑ α : ZC d N', ∑ i1 : Fin (m' + 1) → Fin d,
          ∑ o1 : Fin (m' + 1) → Fin d, term i₁ j' i₂' zA α i1 o1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂' _ => ?_
    rw [TBJunk.sum_eq]
    apply Finset.sum_congr rfl; intro zA _
    apply Finset.sum_congr rfl; intro α _
    rw [Fintype.sum_eq_single (z0 d N')]
    · rw [Fintype.sum_eq_single (blank d N')]
      · apply Finset.sum_congr rfl; intro i1 _
        apply Finset.sum_congr rfl; intro o1 _
        simp only [TBJunk.beta_mk, TBJunk.gamma_mk, TBJunk.i1_mk, TBJunk.o1_mk, TBJunk.zA_mk,
          TBJunk.alpha_mk, and_self, if_true, term, smul_smul]
        congr 1
        rw [star_mul, star_mul]
        ring
      · intro γ hγ
        refine Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun o1 _ => ?_
        simp [hγ]
    · intro β hβ
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun i1 _ =>
        Finset.sum_eq_zero fun o1 _ => ?_
      simp [hβ]
  rw [h1]
  simp_rw [Finset.smul_sum]
  change (∑ i₁, ∑ j', ∑ i₂', ∑ zA, ∑ α, ∑ i1, ∑ o1, term i₁ j' i₂' zA α i1 o1) =
    ∑ zA, ∑ i₂', ∑ i1, ∑ o1, ∑ i₁, ∑ α, ∑ j', term i₁ j' i₂' zA α i1 o1
  trans ∑ i₁, ∑ j', ∑ zA, ∑ i₂', ∑ i1, ∑ o1, ∑ α, term i₁ j' i₂' zA α i1 o1
  · apply Finset.sum_congr rfl; intro i₁ _
    apply Finset.sum_congr rfl; intro j' _
    trans ∑ zA, ∑ i₂', ∑ α, ∑ i1, ∑ o1, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    apply Finset.sum_congr rfl; intro zA _
    apply Finset.sum_congr rfl; intro i₂' _
    trans ∑ i1, ∑ α, ∑ o1, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
  trans ∑ i₁, ∑ zA, ∑ i₂', ∑ i1, ∑ o1, ∑ α, ∑ j', term i₁ j' i₂' zA α i1 o1
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    trans ∑ zA, ∑ j', ∑ i₂', ∑ i1, ∑ o1, ∑ α, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun zA _ => ?_
    trans ∑ i₂', ∑ j', ∑ i1, ∑ o1, ∑ α, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun i₂' _ => ?_
    trans ∑ i1, ∑ j', ∑ o1, ∑ α, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun i1 _ => ?_
    trans ∑ o1, ∑ j', ∑ α, term i₁ j' i₂' zA α i1 o1
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun o1 _ => Finset.sum_comm
  trans ∑ zA, ∑ i₁, ∑ i₂', ∑ i1, ∑ o1, ∑ α, ∑ j', term i₁ j' i₂' zA α i1 o1
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun zA _ => ?_
  trans ∑ i₂', ∑ i₁, ∑ i1, ∑ o1, ∑ α, ∑ j', term i₁ j' i₂' zA α i1 o1
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun i₂' _ => ?_
  trans ∑ i1, ∑ i₁, ∑ o1, ∑ α, ∑ j', term i₁ j' i₂' zA α i1 o1
  · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm

/-- **`α` contraction via eq. `port-projection` (A3 lifted)** (UB plan §2.9 (R2) step 2, module 26
`contract_alpha`): contracting `(α, j')` against `λ_B*` applies `PortData.port_projection` to
`middleData d N'` with external registers `X = Unit`, `X' = R0Ext d m' I` and middle operator
`r0Mid d m' N' A`, pulling out `B jj` on the left and leaving `r0ExpectSlice`.

Proof sketch.  Check entrywise at `(t'', t)`.  Substitute `stine_route_zero` into each summand
(where `β = z0` and `γ = blank`).  Identify the sum over `(α, j')` as entry
`((t'', jj), (R0ExtA2.mk zA i i₂', R0ExtA1.mk i1 o1 i₁)) (t, ())` of
`((middleData d N').junkMap B ⊗ₖ 1)ᴴ * ((middleData d N').decoderEnv J ⊗ₖ 1) * progLift J r0Mid *
((middleData d N').progT B ⊗ₖ 1)` (by `PortData.junkMap_apply`).  Apply
`PortData.port_projection (middleData d N') hB (r0Mid d m' N' A)`, giving
`((stine B ⊗ₖ 1) * (middleData d N').expectExt ((√G_B ⊗ₖ 1) * r0Mid))`, whose entry at
`((t'', jj), ext) (t, ())` equals `(B jj * r0ExpectSlice d m' N' A ext.1 ext.2) t'' t`. -/
theorem contract_alpha (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1)
    (zA : ZC d m') (i : I) (i₂' : Fin m' → I)
    (i1 o1 : Fin (m' + 1) → Fin d) (i₁ : Fin (m' + 1) → I) (jj : J) :
    ∑ α : ZC d N', ∑ j' : Fin N' → J,
        star ((middleData d N').junkVecZ B α j') •
        K0 d m' N' A B
          (i₁, Fin.insertNth (zcSlot α) jj j', Fin.insertNth (zcSlot zA) i i₂',
            TBJunk.mk zA α (z0 d N') (blank d N') i1 o1) =
      B jj * r0ExpectSlice d m' N' A (R0ExtA2.mk zA i i₂') (R0ExtA1.mk i1 o1 i₁) := by
  let ext : R0Ext d m' I := (R0ExtA2.mk zA i i₂', R0ExtA1.mk i1 o1 i₁)
  let M := ((middleData d N').decoderEnv J ⊗ₖ (1 : CMatrix (R0Ext d m' I))) *
      progLift J (r0Mid d m' N' A) *
      ((middleData d N').progT B ⊗ₖ (1 : CMatrix Unit))
  ext t'' t
  have hlhs :
      (∑ α : ZC d N', ∑ j' : Fin N' → J,
        star ((middleData d N').junkVecZ B α j') •
        K0 d m' N' A B
          (i₁, Fin.insertNth (zcSlot α) jj j', Fin.insertNth (zcSlot zA) i i₂',
            TBJunk.mk zA α (z0 d N') (blank d N') i1 o1)) t'' t =
      (((middleData d N').junkMap B ⊗ₖ (1 : CMatrix (R0Ext d m' I)))ᴴ * M)
        ((t'', jj), ext) (t, ()) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_apply,
      UBRouteZeroLiftAux.sum_kron_one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single t'']
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single jj]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        have hs := stine_route_zero d m' N' A B i₁ j' i₂'
          (TBJunk.mk zA α (z0 d N') (blank d N') i1 o1) i jj t'' t
        simp only [TBJunk.alpha_mk, TBJunk.zA_mk, TBJunk.beta_mk, TBJunk.gamma_mk, TBJunk.i1_mk,
          TBJunk.o1_mk, and_self, if_true] at hs
        rw [hs]
        simp [Matrix.conjTranspose_apply, PortData.junkMap_apply, M, ext]
      · intro jj₁ hjj₁
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Matrix.conjTranspose_apply, PortData.junkMap_apply, hjj₁]
    · intro t₁ ht₁
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ⟨jj₁, j'⟩ _ => ?_
      simp [Matrix.conjTranspose_apply, PortData.junkMap_apply, ht₁]
  rw [hlhs]
  have hproj : ((middleData d N').junkMap B ⊗ₖ (1 : CMatrix (R0Ext d m' I)))ᴴ * M =
      (stine B ⊗ₖ (1 : CMatrix (R0Ext d m' I))) *
        (middleData d N').expectExt
          (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0Ext d m' I))) * r0Mid d m' N' A) := by
    simpa only [M, Matrix.mul_assoc] using
      PortData.port_projection (middleData d N') hB (r0Mid d m' N' A)
  rw [hproj, Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t' _ => ?_
  simp [stine_apply, r0ExpectSlice, ext]

/-- Combined result of `UBRouteZeroLift` (entry point for `UBRouteZero.proj_route_zero`):
after contracting the fillers `(β, γ)` and the `B` junk `(α, j')`, `B jj` factors out on the left,
leaving the remaining contractions over `(zA, i₂')` (`UBRouteZero.contract_ZA`) and `(i1, o1, i₁)`
(`UBRouteZero.contract_first_program`) on `r0ExpectSlice`. -/
theorem route_zero_after_alpha (d m' N' : ℕ) [NeZero d] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hB : ∑ j, (B j)ᴴ * B j = 1) (i : I) (jj : J) :
    ∑ u : (Fin (m' + 1) → I) × (Fin N' → J) × (Fin m' → I) × TBJunk d m' N',
        star (if u.2.2.2.beta = z0 d N' ∧ u.2.2.2.gamma = blank d N' then
          progCalls (bellData d m').rt A u.2.2.2.i1 u.2.2.2.o1 u.1 *
            (bellData d m').junkVecZ A u.2.2.2.zA u.2.2.1 *
            (middleData d N').junkVecZ B u.2.2.2.alpha u.2.1
        else 0) •
        K0 d m' N' A B
          (u.1, Fin.insertNth (zcSlot u.2.2.2.alpha) jj u.2.1,
            Fin.insertNth (zcSlot u.2.2.2.zA) i u.2.2.1, u.2.2.2) =
      B jj *
        ∑ zA : ZC d m', ∑ i₂' : Fin m' → I,
          ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ i₁ : Fin (m' + 1) → I,
            (star (progCalls (bellData d m').rt A i1 o1 i₁) *
              star ((bellData d m').junkVecZ A zA i₂')) •
            r0ExpectSlice d m' N' A (R0ExtA2.mk zA i i₂') (R0ExtA1.mk i1 o1 i₁) := by
  rw [contract_fillers]
  simp_rw [contract_alpha d m' N' A B hB, ← Matrix.mul_smul, ← Matrix.mul_sum]

end

end Indefinite.UB
