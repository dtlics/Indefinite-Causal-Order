import Indefinite.UBThreeBatchCircuit
import Indefinite.UBTwoProgInst

/-!
# Three-batch circuit, route 0, part A: external registers and lifted operators (`UBRouteZeroLiftA`)

Upper-bound track, wave 3.  Self-contained first part of the module `UBRouteZeroLift`; consumers
(`UBRouteZero`, and through it `UBThreeBatchTheorem`) import `Indefinite.UBRouteZeroLift` only,
which imports this file and adds the stage contractions, `stine_route_zero`, `contract_fillers`,
`contract_alpha` and `route_zero_after_alpha`.

**Paper.**
* Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`, Figure
  `batches`): on control `|0⟩`, the circuit applies `T | p(X₁) T_B | J | U_B p(D) U_A f(X₂)`.
* Appendix G.1 (`sections/decoder.tex`, `app:ports`, eq. `port-projection`):
  `Λ_B† U_B Y T_B = V_B E_B[√G_B Y]` for `Y` acting on the target, the retained `B` halves and
  external registers.
* Appendix G.3 (`sections/decoder.tex`, `app:two-programs`): `E_B[√G_B p(D) (W₂ f(X₂) J₂)(T₁† p(X₁) T₁)]`.

**Plan.**  Tier C outline, Part 5.5, row `UBRouteZeroLift` (imports `UBThreeBatchCircuit`,
`UBTwoProgInst`).  Source plan upper-bound outline: §2.9 ((R2), steps 1–2) and §5.2 module 26.

## Contents

* Compact external-register wrappers `R0ExtA1` (`(ℐ¹, O¹, ℰ¹)` of the first `A` program),
  `R0ExtA2` (`(Z_A, i, e2')` of the decoded second `A` program) and `R0Ext := R0ExtA2 × R0ExtA1`;
* Register equivalences `UBRouteZeroLiftAux.r0BotEquiv`, `r0TopEquiv`;
* Lifted operators `r0BotRaw`, `r0Bot` (`p(X₁) T₁`), `r0TopRaw`, `r0Top` (`p(D) U_A^ℰ f(X₂) J₂`),
  `r0Mid` (`Y = (r0Top ⊗ 1) * r0Bot`, in the exact layout of `PortData.port_projection`), and
  `r0ExpectSlice` (the `(a2, a1)` slice of `E_B[(√G_B ⊗ 1) r0Mid]`), with their entry and
  multiplication lemmas (`r0Bot_apply`, `r0BotRaw_apply`, `r0Top_apply`, `r0TopRaw_apply`,
  `sqrtGram_mul_r0Top`, `sqrtGram_mul_r0Top_apply`, `r0Mid_apply`, `sqrtGram_mul_r0Mid_apply`,
  `r0ExpectSlice_apply`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### External registers for route 0 (`R0ExtA1`, `R0ExtA2`, `R0Ext`) -/

/-- External registers `(ℐ¹, O¹, ℰ¹)` of the first `A` program carried across the middle `B`
batch on route `0`, wrapped as a `def` so `Fintype` and `DecidableEq` stay compact. -/
def R0ExtA1 (d m' : ℕ) (I : Type) : Type :=
  (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → I)

instance R0ExtA1.instFintype (d m' : ℕ) (I : Type) [Fintype I] : Fintype (R0ExtA1 d m' I) :=
  let hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  let hE : Fintype (Fin (m' + 1) → I) := inferInstance
  @instFintypeProd _ _ hP (@instFintypeProd _ _ hP hE)

instance R0ExtA1.instDecidableEq (d m' : ℕ) (I : Type) [DecidableEq I] :
    DecidableEq (R0ExtA1 d m' I) :=
  let hP : DecidableEq (Fin (m' + 1) → Fin d) := inferInstance
  let hE : DecidableEq (Fin (m' + 1) → I) := inferInstance
  @instDecidableEqProd _ _ hP (@instDecidableEqProd _ _ hP hE)

namespace R0ExtA1
variable {d m' : ℕ} {I : Type}

def mk (i1 o1 : Fin (m' + 1) → Fin d) (e1 : Fin (m' + 1) → I) : R0ExtA1 d m' I := (i1, o1, e1)
def i1 (p : R0ExtA1 d m' I) : Fin (m' + 1) → Fin d := Prod.fst p
def o1 (p : R0ExtA1 d m' I) : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd p)
def e1 (p : R0ExtA1 d m' I) : Fin (m' + 1) → I := Prod.snd (Prod.snd p)

section Simp
variable (i1 o1 : Fin (m' + 1) → Fin d) (e1 : Fin (m' + 1) → I)
@[simp] theorem i1_mk : (mk i1 o1 e1).i1 = i1 := rfl
@[simp] theorem o1_mk : (mk i1 o1 e1).o1 = o1 := rfl
@[simp] theorem e1_mk : (mk i1 o1 e1).e1 = e1 := rfl
end Simp

theorem ext {p q : R0ExtA1 d m' I} (h1 : p.i1 = q.i1) (h2 : p.o1 = q.o1) (h3 : p.e1 = q.e1) :
    p = q :=
  Prod.ext h1 (Prod.ext h2 h3)

@[simp] theorem mk_eta (p : R0ExtA1 d m' I) : mk p.i1 p.o1 p.e1 = p := rfl

/-- Splitting a sum over `R0ExtA1 d m' I` into `(i1, o1, e1)`. -/
theorem sum_eq [Fintype I] {M : Type*} [AddCommMonoid M] (f : R0ExtA1 d m' I → M) :
    ∑ p : R0ExtA1 d m' I, f p =
      ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d, ∑ e1 : Fin (m' + 1) → I,
        f (mk i1 o1 e1) := by
  letI hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  letI hE : Fintype (Fin (m' + 1) → I) := inferInstance
  letI h2 := @instFintypeProd _ _ hP hE
  letI h1 := @instFintypeProd _ _ hP h2
  let e : R0ExtA1 d m' I ≃ (Fin (m' + 1) → Fin d) × ((Fin (m' + 1) → Fin d) ×
      (Fin (m' + 1) → I)) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [Fintype.sum_prod_type]

end R0ExtA1

/-- External registers `(Z_A, i, e2')` of the decoded second `A` program (saved junk `Z_A`,
selected environment `i`, and unselected environments `e2'` after `U_A^ℰ`), wrapped as a `def` so
`Fintype` and `DecidableEq` stay compact. -/
def R0ExtA2 (d m' : ℕ) (I : Type) : Type :=
  ZC d m' × I × (Fin m' → I)

instance R0ExtA2.instFintype (d m' : ℕ) (I : Type) [Fintype I] : Fintype (R0ExtA2 d m' I) :=
  let hZA : Fintype (ZC d m') := inferInstance
  let hI : Fintype I := inferInstance
  let hE' : Fintype (Fin m' → I) := inferInstance
  @instFintypeProd _ _ hZA (@instFintypeProd _ _ hI hE')

instance R0ExtA2.instDecidableEq (d m' : ℕ) (I : Type) [DecidableEq I] :
    DecidableEq (R0ExtA2 d m' I) :=
  let hZA : DecidableEq (ZC d m') := inferInstance
  let hI : DecidableEq I := inferInstance
  let hE' : DecidableEq (Fin m' → I) := inferInstance
  @instDecidableEqProd _ _ hZA (@instDecidableEqProd _ _ hI hE')

namespace R0ExtA2
variable {d m' : ℕ} {I : Type}

def mk (zA : ZC d m') (i : I) (e2' : Fin m' → I) : R0ExtA2 d m' I := (zA, i, e2')
def zA (p : R0ExtA2 d m' I) : ZC d m' := Prod.fst p
def i (p : R0ExtA2 d m' I) : I := Prod.fst (Prod.snd p)
def e2' (p : R0ExtA2 d m' I) : Fin m' → I := Prod.snd (Prod.snd p)

section Simp
variable (zA : ZC d m') (i : I) (e2' : Fin m' → I)
@[simp] theorem zA_mk : (mk zA i e2').zA = zA := rfl
@[simp] theorem i_mk : (mk zA i e2').i = i := rfl
@[simp] theorem e2'_mk : (mk zA i e2').e2' = e2' := rfl
end Simp

theorem ext {p q : R0ExtA2 d m' I} (h1 : p.zA = q.zA) (h2 : p.i = q.i) (h3 : p.e2' = q.e2') :
    p = q :=
  Prod.ext h1 (Prod.ext h2 h3)

@[simp] theorem mk_eta (p : R0ExtA2 d m' I) : mk p.zA p.i p.e2' = p := rfl

/-- Splitting a sum over `R0ExtA2 d m' I` into `(zA, i, e2')`. -/
theorem sum_eq [Fintype I] {M : Type*} [AddCommMonoid M] (f : R0ExtA2 d m' I → M) :
    ∑ p : R0ExtA2 d m' I, f p =
      ∑ zA : ZC d m', ∑ i : I, ∑ e2' : Fin m' → I, f (mk zA i e2') := by
  letI hZA : Fintype (ZC d m') := inferInstance
  letI hI : Fintype I := inferInstance
  letI hE' : Fintype (Fin m' → I) := inferInstance
  letI h2 := @instFintypeProd _ _ hI hE'
  letI h1 := @instFintypeProd _ _ hZA h2
  let e : R0ExtA2 d m' I ≃ ZC d m' × (I × (Fin m' → I)) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun zA _ => ?_
  rw [Fintype.sum_prod_type]

end R0ExtA2

/-- Combined external registers `R0ExtA2 × R0ExtA1` held beside `(target, ℐ^B)` during the
`B`-port projection (`PortData.port_projection`) on route `0`. -/
abbrev R0Ext (d m' : ℕ) (I : Type) : Type :=
  R0ExtA2 d m' I × R0ExtA1 d m' I

/-! ### Register equivalences and Kronecker-sum helpers -/

namespace UBRouteZeroLiftAux

/-- Reorder `AReg d m' I × 𝒬` as `(Fin d × 𝒬) × R0ExtA1 d m' I` (output of `p(X₁) T₁`). -/
def r0BotEquiv (d m' N' : ℕ) (I : Type) :
    AReg d m' I × (Fin (N' + 1) → Fin d) ≃
      (Fin d × (Fin (N' + 1) → Fin d)) × R0ExtA1 d m' I where
  toFun p := ((p.1.1.1.1, p.2), R0ExtA1.mk p.1.1.1.2 p.1.1.2 p.1.2)
  invFun q := ((((q.1.1, q.2.i1), q.2.o1), q.2.e1), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reorder `(((Fin d × Z_A) × (I × ℰ'_A)) × 𝒬)` as `(Fin d × 𝒬) × R0ExtA2 d m' I` (output of
`p(D) U_A^ℰ f(X₂) J₂`). -/
def r0TopEquiv (d m' N' : ℕ) (I : Type) :
    (((Fin d × ZC d m') × (I × (Fin m' → I))) × (Fin (N' + 1) → Fin d)) ≃
      (Fin d × (Fin (N' + 1) → Fin d)) × R0ExtA2 d m' I where
  toFun p := ((p.1.1.1, p.2), R0ExtA2.mk p.1.1.2 p.1.2.1 p.1.2.2)
  invFun q := (((q.1.1, q.2.zA), (q.2.i, q.2.e2')), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (M : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (M ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, M i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

theorem sum_mul_kron_one {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (M : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, f b * (M ⊗ₖ (1 : Matrix p p ℂ)) b (i, k) = ∑ a, f (a, k) * M a i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero]

end UBRouteZeroLiftAux

/-! ### Lifted operators for route 0 (`r0Bot`, `r0Top`, `r0Mid`, `r0ExpectSlice`) -/

section LiftedOps

variable (d m' N' : ℕ) [NeZero d] {I : Type} [Fintype I] [DecidableEq I]
  (A : I → CMatrix (Fin d))

/-- First-half operator `p(X₁) T₁` on `AReg d m' I × 𝒬` (in the layout of `UBTwoProgInst`,
matching the rightmost factor of `Mop_eq_sqrtGram_split`). -/
def r0BotRaw :
    Matrix (AReg d m' I × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  midLift (Fin (m' + 1) → I) (pXacc d m' N') *
    (crossT m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))

/-- `p(X₁) T₁` reindexed with `(target, ℐ^B)` first and the first `A` program `R0ExtA1` as the
external register. -/
def r0Bot :
    Matrix ((Fin d × (Fin (N' + 1) → Fin d)) × R0ExtA1 d m' I)
      (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  Matrix.reindex (UBRouteZeroLiftAux.r0BotEquiv d m' N' I) (Equiv.refl _) (r0BotRaw d m' N' A)

/-- Second-half operator `p(D) U_A^ℰ f(X₂) J₂` with permuted `A₂` environments (ready to contract
against `Λ_A†` to produce `W f(X₂) J₂` in `UBRouteZero.contract_ZA`). -/
def r0TopRaw :
    Matrix (((Fin d × ZC d m') × (I × (Fin m' → I))) × (Fin (N' + 1) → Fin d))
      (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  midLift (I × (Fin m' → I)) (midLift (ZC d m') (cfc TC.pf (Dop d N'))) *
    ((bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
    midLift (Fin (m' + 1) → I) (fXacc d m' N') *
    (crossJ m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))

/-- `p(D) U_A^ℰ f(X₂) J₂` reindexed with `(target, ℐ^B)` first and `R0ExtA2` as the external
register. -/
def r0Top :
    Matrix ((Fin d × (Fin (N' + 1) → Fin d)) × R0ExtA2 d m' I)
      (Fin d × (Fin (N' + 1) → Fin d)) ℂ :=
  Matrix.reindex (UBRouteZeroLiftAux.r0TopEquiv d m' N' I) (Equiv.refl _) (r0TopRaw d m' N' A)

/-- Combined middle operator `Y = (p(D) U_A^ℰ f(X₂) J₂) (p(X₁) T₁)` of route `0` (UB plan §2.9
(R2), step 2), acting on `(Fin d × 𝒬)` with external registers `Unit → R0Ext d m' I`, in the
exact input layout of `PortData.port_projection` (`progLift J (r0Mid d m' N' A)`). -/
def r0Mid :
    Matrix ((Fin d × (Fin (N' + 1) → Fin d)) × R0Ext d m' I)
      ((Fin d × (Fin (N' + 1) → Fin d)) × Unit) ℂ :=
  Matrix.reindex
    (Equiv.prodAssoc (Fin d × (Fin (N' + 1) → Fin d)) (R0ExtA2 d m' I) (R0ExtA1 d m' I))
    (Equiv.prodPUnit (Fin d × (Fin (N' + 1) → Fin d))).symm
    ((r0Top d m' N' A ⊗ₖ (1 : CMatrix (R0ExtA1 d m' I))) * r0Bot d m' N' A)

/-- The `(a2, a1)` slice of `E_B[(√G_B ⊗ 1) r0Mid]` on the target `Fin d`: the operator remaining
after `B` is decoded and `(α, j')` is contracted against `λ_B` (`contract_alpha`). -/
def r0ExpectSlice (a2 : R0ExtA2 d m' I) (a1 : R0ExtA1 d m' I) : CMatrix (Fin d) :=
  Matrix.of fun t' t =>
    (middleData d N').expectExt
      (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0Ext d m' I))) * r0Mid d m' N' A)
      (t', (a2, a1)) (t, ())

@[simp] theorem r0Bot_apply (t₂ : Fin d) (xB₁ : Fin (N' + 1) → Fin d) (a1 : R0ExtA1 d m' I)
    (p : Fin d × (Fin (N' + 1) → Fin d)) :
    r0Bot d m' N' A ((t₂, xB₁), a1) p =
      r0BotRaw d m' N' A ((((t₂, a1.i1), a1.o1), a1.e1), xB₁) p :=
  rfl

/-- Entry formula for `r0BotRaw`: `p(X₁)` applied to the slice of `T₁` at environment `e`. -/
theorem r0BotRaw_apply (q : AReg0 d m') (e : Fin (m' + 1) → I)
    (xB₁ : Fin (N' + 1) → Fin d) (t : Fin d) (xB : Fin (N' + 1) → Fin d) :
    r0BotRaw d m' N' A ((q, e), xB₁) (t, xB) =
      ∑ q₁ : AReg0 d m', pXacc d m' N' (q, xB₁) (q₁, xB) * crossT m' A (q₁, e) t := by
  rw [r0BotRaw, Matrix.mul_apply, UBRouteZeroLiftAux.sum_mul_kron_one, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Fintype.sum_eq_single e]
  · simp [midLift_apply]
  · intro e' he'
    simp [midLift_apply, Ne.symm he']

@[simp] theorem r0Top_apply (t' : Fin d) (xB' : Fin (N' + 1) → Fin d) (a2 : R0ExtA2 d m' I)
    (p₂ : Fin d × (Fin (N' + 1) → Fin d)) :
    r0Top d m' N' A ((t', xB'), a2) p₂ =
      r0TopRaw d m' N' A (((t', a2.zA), (a2.i, a2.e2')), xB') p₂ :=
  rfl

/-- Entry formula for `r0TopRaw`: `p(D) U_A^ℰ f(X₂) J₂` at permuted environment `(i, e2')` equals
`dec0Core` applied to the slice of `J₂` at `Fin.insertNth (zcSlot zA) i e2'`.

Proof sketch.  Expand the first three factors of `r0TopRaw` at row `(((t', zA), (i, e2')), xB')`
and column `((q₂, e₂), xB₁)`: `midLift` on `cfc TC.pf (Dop d N')` fixes `(zA, i, e2')`,
`decoderEnv_apply` forces `e₂' = Fin.insertNth (zcSlot zA) i e2'` and evaluates `(bellData d m').decoder`,
and `midLift` on `fXacc d m' N'` forces `e₂ = e₂'`, reconstructing `dec0Core d m' N' ((t', zA), xB') (q₂, xB₁)`.
Finally multiply by `crossJ m' A ⊗ₖ 1` (`UBRouteZeroLiftAux.sum_mul_kron_one`), collapsing `e₂` to
`Fin.insertNth (zcSlot zA) i e2'`. -/
theorem r0TopRaw_apply (t' : Fin d) (zA : ZC d m') (i : I) (e2' : Fin m' → I)
    (xB' : Fin (N' + 1) → Fin d) (t₂ : Fin d) (xB₁ : Fin (N' + 1) → Fin d) :
    r0TopRaw d m' N' A (((t', zA), (i, e2')), xB') (t₂, xB₁) =
      ∑ q₂ : AReg0 d m',
        dec0Core d m' N' ((t', zA), xB') (q₂, xB₁) *
          crossJ m' A (q₂, Fin.insertNth (zcSlot zA) i e2') t₂ := by
  let e₀ : Fin (m' + 1) → I := Fin.insertNth (zcSlot zA) i e2'
  let M₁ := midLift (I × (Fin m' → I)) (midLift (ZC d m') (cfc TC.pf (Dop d N')))
  let M₂ := (bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))
  let M₃ := midLift (Fin (m' + 1) → I) (fXacc d m' N')
  have h12 : ∀ (q : AReg0 d m') (e : Fin (m' + 1) → I) (x : Fin (N' + 1) → Fin d),
      (M₁ * M₂) (((t', zA), (i, e2')), xB') ((q, e), x) =
        if e₀ = e then
          (midLift (ZC d m') (cfc TC.pf (Dop d N')) *
              ((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))))
            ((t', zA), xB') (q, x)
        else 0 := by
    intro q e x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [M₁, M₂]
    rw [Fintype.sum_prod_type]
    calc ∑ p₁ : Fin d × ZC d m', ∑ ε₁ : I × (Fin m' → I), ∑ x₁ : Fin (N' + 1) → Fin d,
            midLift (I × (Fin m' → I)) (midLift (ZC d m') (cfc TC.pf (Dop d N')))
              (((t', zA), (i, e2')), xB') ((p₁, ε₁), x₁) *
            ((bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))
              ((p₁, ε₁), x₁) ((q, e), x)
        = ∑ p₁ : Fin d × ZC d m',
            midLift (ZC d m') (cfc TC.pf (Dop d N')) ((t', zA), xB') (p₁, x) *
              (bellData d m').decoderEnv I (p₁, (i, e2')) (q, e) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Fintype.sum_eq_single (i, e2')]
          · rw [Fintype.sum_eq_single x]
            · simp [midLift_apply]
            · intro x₁ hx₁
              simp [Matrix.one_apply_ne hx₁]
          · intro ε₁ hε₁
            refine Finset.sum_eq_zero fun x₁ _ => ?_
            simp [midLift_apply, Ne.symm hε₁]
      _ = ∑ t₁ : Fin d,
            cfc TC.pf (Dop d N') (t', xB') (t₁, x) *
              (if e₀ = e then (bellData d m').decoder (t₁, zA) q else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Fintype.sum_eq_single zA]
          · simp [midLift_apply, PortData.decoderEnv_apply, e₀]
          · intro z₁ hz₁
            simp [midLift_apply, Ne.symm hz₁]
      _ = if e₀ = e then
            (midLift (ZC d m') (cfc TC.pf (Dop d N')) *
                ((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))))
              ((t', zA), xB') (q, x)
          else 0 := by
          by_cases he : e₀ = e
          · simp only [he, if_true]
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Fintype.sum_eq_single zA]
            · rw [Fintype.sum_eq_single x]
              · simp [midLift_apply]
              · intro x₁ hx₁
                simp [Matrix.one_apply_ne hx₁]
            · intro z₁ hz₁
              refine Finset.sum_eq_zero fun x₁ _ => ?_
              simp [midLift_apply, Ne.symm hz₁]
          · simp [he]
  have h123 : ∀ (q₂ : AReg0 d m') (e₂ : Fin (m' + 1) → I),
      (M₁ * M₂ * M₃) (((t', zA), (i, e2')), xB') ((q₂, e₂), xB₁) =
        if e₀ = e₂ then dec0Core d m' N' ((t', zA), xB') (q₂, xB₁) else 0 := by
    intro q₂ e₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc ∑ b : AReg0 d m' × (Fin (m' + 1) → I), ∑ x : Fin (N' + 1) → Fin d,
            (M₁ * M₂) (((t', zA), (i, e2')), xB') (b, x) *
              M₃ (b, x) ((q₂, e₂), xB₁)
        = ∑ q : AReg0 d m', ∑ x : Fin (N' + 1) → Fin d,
            (M₁ * M₂) (((t', zA), (i, e2')), xB') ((q, e₂), x) *
              fXacc d m' N' (q, x) (q₂, xB₁) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Fintype.sum_eq_single e₂]
          · refine Finset.sum_congr rfl fun x _ => ?_
            simp [M₃, midLift_apply]
          · intro e he
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [M₃, midLift_apply, he]
      _ = if e₀ = e₂ then dec0Core d m' N' ((t', zA), xB') (q₂, xB₁) else 0 := by
          by_cases he : e₀ = e₂
          · simp only [he, if_true]
            rw [dec0Core, Matrix.mul_apply]
            conv_rhs => rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro q _
            apply Finset.sum_congr rfl
            intro x _
            rw [h12, if_pos he]
          · simp only [he, if_false]
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun x _ => ?_
            rw [h12, if_neg he, zero_mul]
  show (M₁ * M₂ * M₃ * (crossJ m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))))
      (((t', zA), (i, e2')), xB') (t₂, xB₁) = _
  rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_mul_kron_one, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [Fintype.sum_eq_single e₀]
  · rw [h123, if_pos rfl]
  · intro e₂ he₂
    rw [h123, if_neg (Ne.symm he₂), zero_mul]

/-- Left-multiplying `r0Top` by `√G_B ⊗ 1` merges `√G_B` with `p(D)` inside `r0TopRaw` (producing
`√G_B p(D) = 1 + Z`, for `UBRouteZero.contract_ZA`). -/
theorem sqrtGram_mul_r0Top :
    ((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A =
      Matrix.reindex (UBRouteZeroLiftAux.r0TopEquiv d m' N' I) (Equiv.refl _)
        (midLift (I × (Fin m' → I))
            (midLift (ZC d m') ((middleData d N').sqrtGram * cfc TC.pf (Dop d N'))) *
          ((bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
          midLift (Fin (m' + 1) → I) (fXacc d m' N') *
          (crossJ m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))) := by
  have hS : (middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I)) =
      Matrix.reindex (UBRouteZeroLiftAux.r0TopEquiv d m' N' I)
        (UBRouteZeroLiftAux.r0TopEquiv d m' N' I)
        (midLift (I × (Fin m' → I)) (midLift (ZC d m') (middleData d N').sqrtGram)) := by
    ext ⟨⟨t', x'⟩, a2⟩ ⟨⟨t, x⟩, b2⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, UBRouteZeroLiftAux.r0TopEquiv, Equiv.coe_fn_symm_mk, midLift_apply,
      Prod.mk.injEq]
    by_cases h : a2 = b2
    · subst h; simp
    · have hne : ¬ ((a2.i = b2.i ∧ a2.e2' = b2.e2') ∧ a2.zA = b2.zA) :=
        fun ⟨⟨hi, he⟩, hz⟩ => h (R0ExtA2.ext hz hi he)
      by_cases h1 : a2.i = b2.i ∧ a2.e2' = b2.e2'
      · have hz : a2.zA ≠ b2.zA := fun hz => hne ⟨h1, hz⟩
        simp [h, h1, hz]
      · simp [h, h1]
  rw [hS, r0Top, r0TopRaw, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [← UBCrossingAux.midLift_mul, ← UBCrossingAux.midLift_mul]

/-- Entrywise form of `sqrtGram_mul_r0Top` (for `UBRouteZero.contract_ZA`). -/
theorem sqrtGram_mul_r0Top_apply (t' : Fin d) (xB' : Fin (N' + 1) → Fin d) (a2 : R0ExtA2 d m' I)
    (p₂ : Fin d × (Fin (N' + 1) → Fin d)) :
    (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A)
        ((t', xB'), a2) p₂ =
      (midLift (I × (Fin m' → I))
          (midLift (ZC d m') ((middleData d N').sqrtGram * cfc TC.pf (Dop d N'))) *
        ((bellData d m').decoderEnv I ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
        midLift (Fin (m' + 1) → I) (fXacc d m' N') *
        (crossJ m' A ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))))
        (((t', a2.zA), (a2.i, a2.e2')), xB') p₂ := by
  rw [sqrtGram_mul_r0Top]
  rfl

/-- Entry formula for `r0Mid`: composition of `r0Top` and `r0Bot` over `(t₂, xB₁)`. -/
theorem r0Mid_apply (p' : Fin d × (Fin (N' + 1) → Fin d)) (a2 : R0ExtA2 d m' I)
    (a1 : R0ExtA1 d m' I) (p : Fin d × (Fin (N' + 1) → Fin d)) :
    r0Mid d m' N' A (p', (a2, a1)) (p, ()) =
      ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
        r0Top d m' N' A (p', a2) p₂ * r0Bot d m' N' A (p₂, a1) p := by
  show ((r0Top d m' N' A ⊗ₖ (1 : CMatrix (R0ExtA1 d m' I))) * r0Bot d m' N' A) ((p', a2), a1) p = _
  rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul]

/-- Left-multiplying `r0Mid` by `√G_B ⊗ 1` moves `√G_B` onto `r0Top`. -/
theorem sqrtGram_mul_r0Mid_apply (p' : Fin d × (Fin (N' + 1) → Fin d)) (a2 : R0ExtA2 d m' I)
    (a1 : R0ExtA1 d m' I) (p : Fin d × (Fin (N' + 1) → Fin d)) :
    (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0Ext d m' I))) * r0Mid d m' N' A)
        (p', (a2, a1)) (p, ()) =
      ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
        (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A)
          (p', a2) p₂ *
        r0Bot d m' N' A (p₂, a1) p := by
  rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul]
  simp_rw [r0Mid_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Matrix.mul_apply, UBRouteZeroLiftAux.sum_kron_one_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p₁ _ => (mul_assoc _ _ _).symm

/-- Entry formula for `r0ExpectSlice`, separating the `R0ExtA2` factor (`sqrtGram_mul_r0Top`) from
the `R0ExtA1` factor (`r0Bot`) inside `E_B` (ready for `UBRouteZero.contract_ZA` and
`UBRouteZero.contract_first_program`). -/
theorem r0ExpectSlice_apply (a2 : R0ExtA2 d m' I) (a1 : R0ExtA1 d m' I) (t' t : Fin d) :
    r0ExpectSlice d m' N' A a2 a1 t' t =
      ∑ x₁ : Fin (N' + 1) → Fin d, ∑ x₂ : Fin (N' + 1) → Fin d,
        (middleData d N').sigma x₂ x₁ *
          ∑ p₂ : Fin d × (Fin (N' + 1) → Fin d),
            (((middleData d N').sqrtGram ⊗ₖ (1 : CMatrix (R0ExtA2 d m' I))) * r0Top d m' N' A)
              ((t', x₁), a2) p₂ *
            r0Bot d m' N' A (p₂, a1) (t, x₂) := by
  simp only [r0ExpectSlice, Matrix.of_apply, PortData.expectExt_apply, sqrtGram_mul_r0Mid_apply]

end LiftedOps

end

end Indefinite.UB
