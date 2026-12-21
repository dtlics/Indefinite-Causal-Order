import Indefinite.UBRegisters
import Indefinite.UBCrossing
import Indefinite.UBCentered
import Indefinite.TCBase

/-!
# Three-batch circuit, part A: register wrappers, core operators and embeddings (`UBThreeBatchCircuitA`)

Upper-bound track, wave 3.  First part of the module `UBThreeBatchCircuit`; consumers
(`UBRouteOne`, `UBRouteZeroLift`, and through them `UBRouteZero` and `UBThreeBatchTheorem`)
import `Indefinite.UBThreeBatchCircuit` only, which imports this file and adds the four known
stages (`encIso`, `mid1Iso`, `mid2Iso`, `decIso`), `circuit : TC.ThreeBatchData`, the Kraus family
`Kfull`, its branch decomposition `Kfull_ctrl`, `circuit_map` and the stage entry/batch formulas.

**Paper.**  Section 4.2 (`sections/ports.tex`, `sec:simulation`, Theorem 5 `thm:ub-three-batch`,
Figure `batches`) and Appendix G (`sections/decoder.tex`, `app:ports`): the three-batch circuit
uses the accessible correction `X = U_A† (D ⊗ 1) U_A` (`crossXacc m' (Dop d N')`), applying
`p(X₁) T̂_B` before calling `B` (S4: an isometry because `E_B X₁ = U_A† (E_B D) U_A = 0`) and
`p(D) U_A f(X₂)` before decoding `B` (S6: an isometry because
`f(X₂) U_A† p(D)² U_A f(X₂) = f(X₂)(1 + X₂) f(X₂) = 1`).

**Plan.**  Tier C outline, Part 5.5, row `UBThreeBatchCircuit` and resolution R2
(`TC.ThreeBatchData`, `TC.threeBatchChannel`).  Source plan upper-bound outline: §1.1 D11–D14,
§1.2 S3–S7, §2.9 ("Register layout", "Stages", D-f, FLAG-8, FLAG-9) and §5.2 module 24.

## Register wrappers

`UBRegisters` defines `W2`, `W3` and `Junk` as `abbrev`s whose raw expansions contain many copies
of `Fin _ → Fin d` and `ZC`, exceeding Lean's default `synthInstance.maxSize` during `DecidableEq`
synthesis (as in `UBOneAA`).  The wrappers `TBW2Tail`, `TBW3Tail` and `TBJunk` are plain `def`s
with compact `Fintype` and `DecidableEq` instances and clean accessors; `TBWork2 := Fin 2 × TBW2Tail`,
`TBWork3 := Fin 2 × TBW3Tail` and `TBJunk` are definitionally equal to `W2`, `W3` and `Junk`.
Similarly, `UBThreeBatchCircuitAux` wraps the untouched-register factors of `place` in `mid₂` and
`dec` (`Mid2_1Rest`, `Dec0Rest1`, `Dec0Rest2`, `Dec1Rest`) and holds the stage register
equivalences and injective basis embeddings.

## Contents

* Register wrappers: `TBW2Tail`, `TBWork2`, `TBW3Tail`, `TBWork3`, `TBJunk` (each with `sum_eq`),
  branch register spaces `TBB1`, `TBB2`, `TBB3`;
* Accessible correction operators: `Xacc`, `pXacc`, `fXacc`, `progMatB`, `dec0Core`, with
  `Xacc_isHermitian`, `norm_Xacc_le`, `spectrum_Xacc_subset`, `pXacc_isHermitian`,
  `pXacc_mul_self`, `fXacc_isHermitian`, `fXacc_mul_pXacc`, `fXacc_mul_one_add_Xacc_mul_fXacc`,
  `progMatB_expect`, `expect_crossXacc`, `expect_Xacc`, `pXacc_progMatB_isometry` (S4) and
  `dec0Core_isometry` (S6);
* In `UBThreeBatchCircuitAux`: basis-injection matrices `injMat`, untouched-factor wrappers
  `Mid2_1Rest`, `Dec0Rest1`, `Dec0Rest2`, `Dec1Rest`, and the register equivalences and injective
  embeddings for all four stages.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix QIT

namespace Indefinite.UB

noncomputable section

/-! ### Register wrappers with compact `Fintype` / `DecidableEq` instances -/

/-- Tail `(t, ℐ¹, O¹, ℐ^B)` of the second workspace `W2 d m' N'`, wrapped as a `def` so `Fintype`
and `DecidableEq` stay compact during instance synthesis. -/
def TBW2Tail (d m' N' : ℕ) : Type :=
  Fin d × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) × (Fin (N' + 1) → Fin d)

instance TBW2Tail.instFintype (d m' N' : ℕ) : Fintype (TBW2Tail d m' N') :=
  let hFd : Fintype (Fin d) := inferInstance
  let hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  let hQ : Fintype (Fin (N' + 1) → Fin d) := inferInstance
  @instFintypeProd _ _ hFd (@instFintypeProd _ _ hP (@instFintypeProd _ _ hP hQ))

instance TBW2Tail.instDecidableEq (d m' N' : ℕ) : DecidableEq (TBW2Tail d m' N') :=
  let hFd : DecidableEq (Fin d) := inferInstance
  let hP : DecidableEq (Fin (m' + 1) → Fin d) := inferInstance
  let hQ : DecidableEq (Fin (N' + 1) → Fin d) := inferInstance
  @instDecidableEqProd _ _ hFd (@instDecidableEqProd _ _ hP (@instDecidableEqProd _ _ hP hQ))

namespace TBW2Tail
variable {d m' N' : ℕ}

def mk (t : Fin d) (i1 o1 : Fin (m' + 1) → Fin d) (iB : Fin (N' + 1) → Fin d) :
    TBW2Tail d m' N' := (t, i1, o1, iB)
def t (p : TBW2Tail d m' N') : Fin d := Prod.fst p
def i1 (p : TBW2Tail d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd p)
def o1 (p : TBW2Tail d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd (Prod.snd p))
def iB (p : TBW2Tail d m' N') : Fin (N' + 1) → Fin d := Prod.snd (Prod.snd (Prod.snd p))

section Simp
variable (t : Fin d) (i1 o1 : Fin (m' + 1) → Fin d) (iB : Fin (N' + 1) → Fin d)
@[simp] theorem t_mk : (mk t i1 o1 iB).t = t := rfl
@[simp] theorem i1_mk : (mk t i1 o1 iB).i1 = i1 := rfl
@[simp] theorem o1_mk : (mk t i1 o1 iB).o1 = o1 := rfl
@[simp] theorem iB_mk : (mk t i1 o1 iB).iB = iB := rfl
end Simp

theorem ext {p q : TBW2Tail d m' N'} (h1 : p.t = q.t) (h2 : p.i1 = q.i1) (h3 : p.o1 = q.o1)
    (h4 : p.iB = q.iB) : p = q :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

@[simp] theorem mk_eta (p : TBW2Tail d m' N') : mk p.t p.i1 p.o1 p.iB = p := rfl

/-- Splitting a sum over `TBW2Tail d m' N'` into `(t, i1, o1, iB)`. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : TBW2Tail d m' N' → M) :
    ∑ p : TBW2Tail d m' N', f p =
      ∑ t : Fin d, ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
        ∑ iB : Fin (N' + 1) → Fin d, f (mk t i1 o1 iB) := by
  letI : Fintype (Fin d) := inferInstance
  letI hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  letI hQ : Fintype (Fin (N' + 1) → Fin d) := inferInstance
  letI h2 := @instFintypeProd _ _ hP hQ
  letI h1 := @instFintypeProd _ _ hP h2
  letI h0 := @instFintypeProd _ _ (inferInstance : Fintype (Fin d)) h1
  let e : TBW2Tail d m' N' ≃ Fin d × ((Fin (m' + 1) → Fin d) ×
      ((Fin (m' + 1) → Fin d) × (Fin (N' + 1) → Fin d))) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2.1 p.2.2.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i1 _ => ?_; rw [Fintype.sum_prod_type]

end TBW2Tail

/-- Second workspace `Fin 2 × TBW2Tail d m' N'` of the three-batch circuit, definitionally equal
to `W2 d m' N'`, with compact `Fintype` and `DecidableEq` synthesis. -/
abbrev TBWork2 (d m' N' : ℕ) : Type :=
  Fin 2 × TBW2Tail d m' N'

/-- Tail `(t, ℐ¹, O¹, ℐ², rawslot, Zslot)` of the third workspace `W3 d m' N'`, wrapped as a `def`
so `Fintype` and `DecidableEq` stay compact. -/
def TBW3Tail (d m' N' : ℕ) : Type :=
  Fin d × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d) ×
    ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N'

instance TBW3Tail.instFintype (d m' N' : ℕ) : Fintype (TBW3Tail d m' N') :=
  let hFd : Fintype (Fin d) := inferInstance
  let hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  let hRaw : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  let hZB : Fintype (ZC d N') := inferInstance
  @instFintypeProd _ _ hFd (@instFintypeProd _ _ hP (@instFintypeProd _ _ hP
    (@instFintypeProd _ _ hP (@instFintypeProd _ _ hRaw hZB))))

instance TBW3Tail.instDecidableEq (d m' N' : ℕ) : DecidableEq (TBW3Tail d m' N') :=
  let hFd : DecidableEq (Fin d) := inferInstance
  let hP : DecidableEq (Fin (m' + 1) → Fin d) := inferInstance
  let hRaw : DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  let hZB : DecidableEq (ZC d N') := inferInstance
  @instDecidableEqProd _ _ hFd (@instDecidableEqProd _ _ hP (@instDecidableEqProd _ _ hP
    (@instDecidableEqProd _ _ hP (@instDecidableEqProd _ _ hRaw hZB))))

namespace TBW3Tail
variable {d m' N' : ℕ}

def mk (t : Fin d) (i1 o1 i2 : Fin (m' + 1) → Fin d)
    (raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (zslot : ZC d N') :
    TBW3Tail d m' N' := (t, i1, o1, i2, raw, zslot)
def t (p : TBW3Tail d m' N') : Fin d := Prod.fst p
def i1 (p : TBW3Tail d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd p)
def o1 (p : TBW3Tail d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd (Prod.snd p))
def i2 (p : TBW3Tail d m' N') : Fin (m' + 1) → Fin d :=
  Prod.fst (Prod.snd (Prod.snd (Prod.snd p)))
def raw (p : TBW3Tail d m' N') : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  Prod.fst (Prod.snd (Prod.snd (Prod.snd (Prod.snd p))))
def zslot (p : TBW3Tail d m' N') : ZC d N' :=
  Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd p))))

section Simp
variable (t : Fin d) (i1 o1 i2 : Fin (m' + 1) → Fin d)
  (raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (z : ZC d N')
@[simp] theorem t_mk : (mk t i1 o1 i2 raw z).t = t := rfl
@[simp] theorem i1_mk : (mk t i1 o1 i2 raw z).i1 = i1 := rfl
@[simp] theorem o1_mk : (mk t i1 o1 i2 raw z).o1 = o1 := rfl
@[simp] theorem i2_mk : (mk t i1 o1 i2 raw z).i2 = i2 := rfl
@[simp] theorem raw_mk : (mk t i1 o1 i2 raw z).raw = raw := rfl
@[simp] theorem zslot_mk : (mk t i1 o1 i2 raw z).zslot = z := rfl
end Simp

theorem ext {p q : TBW3Tail d m' N'} (h1 : p.t = q.t) (h2 : p.i1 = q.i1) (h3 : p.o1 = q.o1)
    (h4 : p.i2 = q.i2) (h5 : p.raw = q.raw) (h6 : p.zslot = q.zslot) : p = q :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))))

@[simp] theorem mk_eta (p : TBW3Tail d m' N') : mk p.t p.i1 p.o1 p.i2 p.raw p.zslot = p := rfl

/-- Splitting a sum over `TBW3Tail d m' N'` into `(t, i1, o1, i2, raw, zslot)`. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : TBW3Tail d m' N' → M) :
    ∑ p : TBW3Tail d m' N', f p =
      ∑ t : Fin d, ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
        ∑ i2 : Fin (m' + 1) → Fin d,
          ∑ raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d), ∑ z : ZC d N',
            f (mk t i1 o1 i2 raw z) := by
  letI hFd : Fintype (Fin d) := inferInstance
  letI hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  letI hRaw : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  letI hZB : Fintype (ZC d N') := inferInstance
  letI h5 := @instFintypeProd _ _ hRaw hZB
  letI h4 := @instFintypeProd _ _ hP h5
  letI h3 := @instFintypeProd _ _ hP h4
  letI h2 := @instFintypeProd _ _ hP h3
  letI h1 := @instFintypeProd _ _ hFd h2
  let e : TBW3Tail d m' N' ≃ Fin d × ((Fin (m' + 1) → Fin d) × ((Fin (m' + 1) → Fin d) ×
      ((Fin (m' + 1) → Fin d) ×
        (((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N')))) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i1 _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o1 _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i2 _ => ?_; rw [Fintype.sum_prod_type]

end TBW3Tail

/-- Third workspace `Fin 2 × TBW3Tail d m' N'` of the three-batch circuit, definitionally equal
to `W3 d m' N'`, with compact `Fintype` and `DecidableEq` synthesis. -/
abbrev TBWork3 (d m' N' : ℕ) : Type :=
  Fin 2 × TBW3Tail d m' N'

/-- Discarded junk `(Z_A, α, β, γ, ℐ¹, O¹)` of the three-batch circuit, definitionally equal to
`Junk d m' N'`, wrapped as a `def` so `Fintype` and `DecidableEq` stay compact. -/
def TBJunk (d m' N' : ℕ) : Type :=
  Junk d m' N'

instance TBJunk.instFintype (d m' N' : ℕ) : Fintype (TBJunk d m' N') :=
  let hZA : Fintype (ZC d m') := inferInstance
  let hZB : Fintype (ZC d N') := inferInstance
  let hRaw : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  let hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  @instFintypeProd _ _ hZA (@instFintypeProd _ _ hZB (@instFintypeProd _ _ hZB
    (@instFintypeProd _ _ hRaw (@instFintypeProd _ _ hP hP))))

instance TBJunk.instDecidableEq (d m' N' : ℕ) : DecidableEq (TBJunk d m' N') :=
  let hZA : DecidableEq (ZC d m') := inferInstance
  let hZB : DecidableEq (ZC d N') := inferInstance
  let hRaw : DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  let hP : DecidableEq (Fin (m' + 1) → Fin d) := inferInstance
  @instDecidableEqProd _ _ hZA (@instDecidableEqProd _ _ hZB (@instDecidableEqProd _ _ hZB
    (@instDecidableEqProd _ _ hRaw (@instDecidableEqProd _ _ hP hP))))

namespace TBJunk
variable {d m' N' : ℕ}

def mk (zA : ZC d m') (α β : ZC d N')
    (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (i1 o1 : Fin (m' + 1) → Fin d) :
    TBJunk d m' N' := (zA, α, β, γ, i1, o1)
def zA (ξ : TBJunk d m' N') : ZC d m' := Prod.fst ξ
def alpha (ξ : TBJunk d m' N') : ZC d N' := Prod.fst (Prod.snd ξ)
def beta (ξ : TBJunk d m' N') : ZC d N' := Prod.fst (Prod.snd (Prod.snd ξ))
def gamma (ξ : TBJunk d m' N') : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  Prod.fst (Prod.snd (Prod.snd (Prod.snd ξ)))
def i1 (ξ : TBJunk d m' N') : Fin (m' + 1) → Fin d :=
  Prod.fst (Prod.snd (Prod.snd (Prod.snd (Prod.snd ξ))))
def o1 (ξ : TBJunk d m' N') : Fin (m' + 1) → Fin d :=
  Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd ξ))))

section Simp
variable (zA : ZC d m') (α β : ZC d N')
  (γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (i1 o1 : Fin (m' + 1) → Fin d)
@[simp] theorem zA_mk : (mk zA α β γ i1 o1).zA = zA := rfl
@[simp] theorem alpha_mk : (mk zA α β γ i1 o1).alpha = α := rfl
@[simp] theorem beta_mk : (mk zA α β γ i1 o1).beta = β := rfl
@[simp] theorem gamma_mk : (mk zA α β γ i1 o1).gamma = γ := rfl
@[simp] theorem i1_mk : (mk zA α β γ i1 o1).i1 = i1 := rfl
@[simp] theorem o1_mk : (mk zA α β γ i1 o1).o1 = o1 := rfl
end Simp

theorem ext {ξ η : TBJunk d m' N'} (h1 : ξ.zA = η.zA) (h2 : ξ.alpha = η.alpha)
    (h3 : ξ.beta = η.beta) (h4 : ξ.gamma = η.gamma) (h5 : ξ.i1 = η.i1) (h6 : ξ.o1 = η.o1) :
    ξ = η :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6))))

@[simp] theorem mk_eta (ξ : TBJunk d m' N') :
    mk ξ.zA ξ.alpha ξ.beta ξ.gamma ξ.i1 ξ.o1 = ξ := rfl

/-- Splitting a sum over `TBJunk d m' N'` into its six coordinates `(zA, α, β, γ, i1, o1)`
(for `UBRouteOne` and `UBRouteZeroLift`). -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : TBJunk d m' N' → M) :
    ∑ ξ : TBJunk d m' N', f ξ =
      ∑ zA : ZC d m', ∑ α : ZC d N', ∑ β : ZC d N',
        ∑ γ : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d),
          ∑ i1 : Fin (m' + 1) → Fin d, ∑ o1 : Fin (m' + 1) → Fin d,
            f (mk zA α β γ i1 o1) := by
  letI hZA : Fintype (ZC d m') := inferInstance
  letI hZB : Fintype (ZC d N') := inferInstance
  letI hRaw : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) := inferInstance
  letI hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  letI h5 : Fintype ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) := @instFintypeProd _ _ hP hP
  letI h4 := @instFintypeProd _ _ hRaw h5
  letI h3 := @instFintypeProd _ _ hZB h4
  letI h2 := @instFintypeProd _ _ hZB h3
  letI h1 := @instFintypeProd _ _ hZA h2
  let e : TBJunk d m' N' ≃ ZC d m' × (ZC d N' × (ZC d N' ×
      (((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) ×
        ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d))))) := Equiv.refl _
  rw [Fintype.sum_equiv e f (fun p => f (mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun zA _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_; rw [Fintype.sum_prod_type]

end TBJunk

/-- Branch register space after `enc` (control removed): `O¹ × (t, ℐ¹)`. -/
abbrev TBB1 (d m' : ℕ) : Type :=
  (Fin (m' + 1) → Fin d) × (Fin d × (Fin (m' + 1) → Fin d))

/-- Branch register space after `mid₁` (control removed): `O^B × (t, ℐ¹, O¹, ℐ^B)`. -/
abbrev TBB2 (d m' N' : ℕ) : Type :=
  (Fin (N' + 1) → Fin d) × TBW2Tail d m' N'

/-- Branch register space after `mid₂` (control removed): `O² × (t, ℐ¹, O¹, ℐ², rawslot, Zslot)`. -/
abbrev TBB3 (d m' N' : ℕ) : Type :=
  (Fin (m' + 1) → Fin d) × TBW3Tail d m' N'

/-! ### Accessible correction operators `X`, `p(X)`, `f(X)` and core isometries (S4, S6) -/

section CoreOps

variable (d m' N' : ℕ) [NeZero d]

/-- **UB §2.9, accessible `X = U_A† (D ⊗ 1) U_A`** on `(t, ℐ_A, O_A, ℐ_B)`: the centred clipped
operator `Dop d N'` conjugated by the accessible Bell decoder `(bellData d m').decoder`. -/
def Xacc :
    Matrix (AReg0 d m' × (Fin (N' + 1) → Fin d)) (AReg0 d m' × (Fin (N' + 1) → Fin d)) ℂ :=
  crossXacc m' (Dop d N')

/-- **UB §2.9, `p(X) = √(1 + X)`** on `(t, ℐ_A, O_A, ℐ_B)` (`mid₁`, branch `c = 0`). -/
def pXacc :
    Matrix (AReg0 d m' × (Fin (N' + 1) → Fin d)) (AReg0 d m' × (Fin (N' + 1) → Fin d)) ℂ :=
  cfc TC.pf (Xacc d m' N')

/-- **UB §2.9, `f(X) = 1 / √(1 + X)`** on `(t, ℐ_A, O_A, ℐ_B)` (`dec`, branch `c = 0`). -/
def fXacc :
    Matrix (AReg0 d m' × (Fin (N' + 1) → Fin d)) (AReg0 d m' × (Fin (N' + 1) → Fin d)) ℂ :=
  cfc TC.ff (Xacc d m' N')

/-- Appending the prepared middle program `|prog_N⟩` on `(ℐ^B, O^B)` next to an `A` program
`AReg0 d m'`: `q ↦ q ⊗ |prog_N⟩` (`T̂_B` lifted to `AReg0 d m'`). -/
def progMatB :
    Matrix ((AReg0 d m' × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) (AReg0 d m') ℂ :=
  Matrix.of fun q a => if q.1.1 = a then (middleData d N').rt q.1.2 q.2 else 0

/-- **UB §2.9 / S6, core of `dec` branch `c = 0`**: `p(D) U_A f(X₂)`, mapping
`(t, ℐ², O², ℐ^B)` to `((t', Z_A), ℐ^B)`. -/
def dec0Core :
    Matrix ((Fin d × ZC d m') × (Fin (N' + 1) → Fin d))
      (AReg0 d m' × (Fin (N' + 1) → Fin d)) ℂ :=
  midLift (ZC d m') (cfc TC.pf (Dop d N')) *
    ((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) *
    fXacc d m' N'

theorem Xacc_isHermitian : (Xacc d m' N').IsHermitian :=
  crossXacc_isHermitian m' Dop_isHermitian

theorem norm_Xacc_le : ‖Xacc d m' N'‖ ≤ 1 / 4 :=
  (norm_crossXacc_le m' (Dop d N')).trans norm_Dop_le

theorem spectrum_Xacc_subset : spectrum ℝ (Xacc d m' N') ⊆ Set.Icc (-(1 / 4)) (1 / 4) :=
  TC.spectrum_subset_Icc (Xacc_isHermitian d m' N') (norm_Xacc_le d m' N')

theorem pXacc_isHermitian : (pXacc d m' N').IsHermitian :=
  TC.cfc_isHermitian TC.pf (Xacc d m' N')

theorem fXacc_isHermitian : (fXacc d m' N').IsHermitian :=
  TC.cfc_isHermitian TC.ff (Xacc d m' N')

/-- `p(X) p(X) = 1 + X` (`spec X ⊆ [−1/4, 1/4]`). -/
theorem pXacc_mul_self : pXacc d m' N' * pXacc d m' N' = 1 + Xacc d m' N' := by
  have h1 : cfc (fun x => TC.pf x * TC.pf x) (Xacc d m' N') =
      cfc (fun x : ℝ => 1 + x) (Xacc d m' N') :=
    cfc_congr fun x hx => TC.pf_mul_self (by linarith [(spectrum_Xacc_subset d m' N' hx).1])
  have h2 : cfc (fun x : ℝ => 1 + x) (Xacc d m' N') = 1 + Xacc d m' N' := by
    rw [← TC.cfc_add_cfc, TC.cfc_const_eq (Xacc_isHermitian d m' N'),
      TC.cfc_id_eq (Xacc_isHermitian d m' N'), Complex.ofReal_one, one_smul]
  rw [pXacc, TC.cfc_mul_cfc, h1, h2]

/-- `f(X) p(X) = 1` (`spec X ⊆ [−1/4, 1/4]`). -/
theorem fXacc_mul_pXacc : fXacc d m' N' * pXacc d m' N' = 1 := by
  have h1 : cfc (fun x => TC.ff x * TC.pf x) (Xacc d m' N') =
      cfc (fun _ : ℝ => (1 : ℝ)) (Xacc d m' N') :=
    cfc_congr fun x hx => TC.ff_mul_pf (by linarith [(spectrum_Xacc_subset d m' N' hx).1])
  rw [fXacc, pXacc, TC.cfc_mul_cfc, h1, TC.cfc_const_eq (Xacc_isHermitian d m' N'),
    Complex.ofReal_one, one_smul]

/-- **S6 algebraic identity**: `f(X) (1 + X) f(X) = 1`. -/
theorem fXacc_mul_one_add_Xacc_mul_fXacc :
    fXacc d m' N' * (1 + Xacc d m' N') * fXacc d m' N' = 1 := by
  have hcomm : pXacc d m' N' * fXacc d m' N' = 1 := by
    rw [pXacc, fXacc, (cfc_commute_cfc TC.pf TC.ff (Xacc d m' N')).eq]
    exact fXacc_mul_pXacc d m' N'
  rw [← pXacc_mul_self d m' N', ← Matrix.mul_assoc (fXacc d m' N'), fXacc_mul_pXacc d m' N',
    Matrix.one_mul, hcomm]

@[simp] theorem progMatB_apply (a' : AReg0 d m') (x o : Fin (N' + 1) → Fin d) (a : AReg0 d m') :
    progMatB d m' N' ((a', x), o) a = if a' = a then (middleData d N').rt x o else 0 :=
  rfl

/-- **A0 for `progMatB`**: `progMatB† (Y ⊗ 1_{O^B}) progMatB = E_B Y`.

Proof sketch.  Entry `(a', a)`: the Kronecker deltas in `progMatB` and `1_{O^B}` collapse the
intermediate sums, leaving `∑ x₁ x₂, (∑ o, rt x₂ o * star (rt x₁ o)) * Y (a', x₁) (a, x₂) =
(middleData d N').expect Y a' a` (`PortData.sigma_eq_mul_conjTranspose`, `PortData.expect_apply`,
identical to `hatGen_expect` in `UBPortProgramA`). -/
private theorem sum_kron_one_mul' {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

private theorem conjTranspose_mul_mul_apply' {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix m l ℂ) (M : Matrix m n ℂ) (B : Matrix n p ℂ) (i : l) (j : p) :
    (Aᴴ * M * B) i j = ∑ a, star (A a i) * ∑ b, M a b * B b j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]

theorem progMatB_expect
    (Y : Matrix (AReg0 d m' × (Fin (N' + 1) → Fin d))
      (AReg0 d m' × (Fin (N' + 1) → Fin d)) ℂ) :
    (progMatB d m' N')ᴴ *
        (Y ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * progMatB d m' N' =
      (middleData d N').expect Y := by
  ext a' a
  rw [conjTranspose_mul_mul_apply', PortData.expect_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single a']
  · simp only [progMatB_apply, if_true]
    have hinner : ∀ (x₁ o : Fin (N' + 1) → Fin d),
        ∑ b, (Y ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) ((a', x₁), o) b *
            progMatB d m' N' b a =
          ∑ x₂, Y (a', x₁) (a, x₂) * (middleData d N').rt x₂ o := by
      intro x₁ o
      rw [sum_kron_one_mul', Fintype.sum_prod_type, Fintype.sum_eq_single a]
      · simp only [progMatB_apply, if_true]
      · intro b hb
        simp only [progMatB_apply, if_neg hb, mul_zero, Finset.sum_const_zero]
    simp only [hinner]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    calc ∑ o, star ((middleData d N').rt x₁ o) *
            ∑ x₂, Y (a', x₁) (a, x₂) * (middleData d N').rt x₂ o
        = ∑ o, ∑ x₂, Y (a', x₁) (a, x₂) *
            ((middleData d N').rt x₂ o * star ((middleData d N').rt x₁ o)) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          ring
      _ = ∑ x₂, ∑ o, Y (a', x₁) (a, x₂) *
            ((middleData d N').rt x₂ o * star ((middleData d N').rt x₁ o)) := Finset.sum_comm
      _ = ∑ x₂, (middleData d N').sigma x₂ x₁ * Y (a', x₁) (a, x₂) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [← Finset.mul_sum, mul_comm, PortData.sigma_eq_mul_conjTranspose, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply]
  · intro b hb
    simp only [progMatB_apply, if_neg hb, star_zero, zero_mul, Finset.sum_const_zero]

/-- **S4 helper**: `E_B (U_A† (F ⊗ 1) U_A) = U_A† (E_B F ⊗ 1_{Z_A}) U_A`.

Proof sketch.  Unfold `crossXacc` and pull `(bellData d m').decoderᴴ` and `(bellData d m').decoder`
out of `(middleData d N').expect` via `PortData.expect_kronecker_one_mul` and
`PortData.expect_mul_kronecker_one`; then check entrywise that
`(middleData d N').expect (midLift (ZC d m') F) = (middleData d N').expect F ⊗ₖ 1_{Z_A}`. -/
theorem expect_crossXacc
    (F : Matrix (Fin d × (Fin (N' + 1) → Fin d)) (Fin d × (Fin (N' + 1) → Fin d)) ℂ) :
    (middleData d N').expect (crossXacc m' F) =
      (bellData d m').decoderᴴ *
        ((middleData d N').expect F ⊗ₖ (1 : CMatrix (ZC d m'))) *
        (bellData d m').decoder := by
  rw [crossXacc, PortData.expect_mul_kronecker_one]
  rw [show ((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ =
      (bellData d m').decoderᴴ ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)) by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]]
  rw [PortData.expect_kronecker_one_mul]
  congr 2
  ext ⟨t', z'⟩ ⟨t, z⟩
  simp only [PortData.expect_apply, midLift_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hz : z' = z
  · simp only [hz, if_true, mul_one]
  · simp only [hz, if_false, mul_zero, Finset.sum_const_zero]

/-- **S4 (`E_B X₁ = U_A† (E_B D) U_A = 0`)**. -/
theorem expect_Xacc : (middleData d N').expect (Xacc d m' N') = 0 := by
  rw [Xacc, expect_crossXacc, expect_Dop, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

/-- **S4, core isometry of `mid₁` branch `c = 0`**: `(p(X₁) ⊗ 1_{O^B}) T̂_B` is an isometry. -/
theorem pXacc_progMatB_isometry :
    ((pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * progMatB d m' N')ᴴ *
        ((pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) * progMatB d m' N') = 1 := by
  have hP : (pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ *
      (pXacc d m' N' ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d))) =
      (1 + Xacc d m' N') ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pXacc_isHermitian d m' N').eq,
      ← Matrix.mul_kronecker_mul, pXacc_mul_self, Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (progMatB d m' N'), hP,
    ← Matrix.mul_assoc, progMatB_expect, PortData.expect_add, PortData.expect_one, expect_Xacc,
    add_zero]

/-- **S6, core isometry of `dec` branch `c = 0`**: `p(D) U_A f(X₂)` is an isometry.

Proof sketch.  Expand `dec0Core` and take `conjTranspose_mul`; simplify the inner
`(midLift (ZC d m') (cfc TC.pf (Dop d N')))ᴴ * midLift (ZC d m') (cfc TC.pf (Dop d N'))` using
`UBCrossingAux.midLift_conjTranspose`, `UBCrossingAux.midLift_mul`, `cfc_pf_Dop_isHermitian` and
`cfc_pf_Dop_mul_self` to `midLift (ZC d m') (1 + Dop d N')`.  Then conjugation by `decoder ⊗ₖ 1`
gives `crossXacc m' (1 + Dop d N') = 1 + Xacc d m' N'` (`crossXacc_add`, `crossXacc_one`), and
`(fXacc d m' N')ᴴ = fXacc d m' N'` reduces the product to `fXacc_mul_one_add_Xacc_mul_fXacc`. -/
theorem dec0Core_isometry : (dec0Core d m' N')ᴴ * dec0Core d m' N' = 1 := by
  have hP : (midLift (ZC d m') (cfc TC.pf (Dop d N')))ᴴ *
      midLift (ZC d m') (cfc TC.pf (Dop d N')) =
      midLift (ZC d m') (1 + Dop d N') := by
    rw [UBCrossingAux.midLift_conjTranspose, ← UBCrossingAux.midLift_mul,
      cfc_pf_Dop_isHermitian.eq, cfc_pf_Dop_mul_self]
  calc (dec0Core d m' N')ᴴ * dec0Core d m' N'
      = (fXacc d m' N')ᴴ * (((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))ᴴ *
          ((midLift (ZC d m') (cfc TC.pf (Dop d N')))ᴴ *
            midLift (ZC d m') (cfc TC.pf (Dop d N'))) *
          ((bellData d m').decoder ⊗ₖ (1 : CMatrix (Fin (N' + 1) → Fin d)))) *
          fXacc d m' N' := by
        simp only [dec0Core, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = fXacc d m' N' * crossXacc m' (1 + Dop d N') * fXacc d m' N' := by
        rw [(fXacc_isHermitian d m' N').eq, hP, ← crossXacc]
    _ = fXacc d m' N' * (1 + Xacc d m' N') * fXacc d m' N' := by
        rw [crossXacc_add, crossXacc_one, ← Xacc]
    _ = 1 := fXacc_mul_one_add_Xacc_mul_fXacc d m' N'

end CoreOps

/-! ### Auxiliary basis injections, untouched-register wrappers and stage equivalences -/

namespace UBThreeBatchCircuitAux

/-- Matrix of a basis map `f : α → β`: entry `(b, a)` is `1` if `b = f a` and `0` otherwise. -/
def injMat {α β : Type*} [DecidableEq β] (f : α → β) : Matrix β α ℂ :=
  Matrix.of fun b a => if b = f a then 1 else 0

@[simp] theorem injMat_apply {α β : Type*} [DecidableEq β] (f : α → β) (b : β) (a : α) :
    injMat f b a = if b = f a then 1 else 0 := rfl

theorem injMat_isometry {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) : (injMat f)ᴴ * injMat f = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f a₁)]
  · simp [injMat, Matrix.one_apply, hf.eq_iff]
  · intro b hb; simp [injMat, hb]

theorem injMat_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (M : Matrix α γ ℂ) (a : α) (c : γ) :
    (injMat f * M) (f a) c = M a c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · simp [injMat]
  · intro a' ha'; simp [injMat, hf.ne ha'.symm]

theorem injMat_mul_apply_of_not_mem {α β γ : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (M : Matrix α γ ℂ) (b : β) (c : γ) (hb : ∀ a, b ≠ f a) :
    (injMat f * M) b c = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun a _ => by simp [injMat, hb a]

/-- Untouched registers `(Zslot, (ℐ¹, O¹))` during the `Ĵ₂` step of `mid₂` branch `c = 1`. -/
def Mid2_1Rest (d m' N' : ℕ) : Type :=
  ZC d N' × ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d))

instance Mid2_1Rest.instFintype (d m' N' : ℕ) : Fintype (Mid2_1Rest d m' N') :=
  @instFintypeProd _ _ (inferInstance : Fintype (ZC d N'))
    (@instFintypeProd _ _ (inferInstance : Fintype (Fin (m' + 1) → Fin d)) inferInstance)

instance Mid2_1Rest.instDecidableEq (d m' N' : ℕ) : DecidableEq (Mid2_1Rest d m' N') :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq (ZC d N'))
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq (Fin (m' + 1) → Fin d)) inferInstance)

/-- Untouched registers `(O^B, Zslot, (ℐ¹, O¹))` during the `dec0Core` step of `dec0`. -/
def Dec0Rest1 (d m' N' : ℕ) : Type :=
  (Fin (N' + 1) → Fin d) × ZC d N' × ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d))

instance Dec0Rest1.instFintype (d m' N' : ℕ) : Fintype (Dec0Rest1 d m' N') :=
  @instFintypeProd _ _ (inferInstance : Fintype (Fin (N' + 1) → Fin d))
    (@instFintypeProd _ _ (inferInstance : Fintype (ZC d N'))
      (@instFintypeProd _ _ (inferInstance : Fintype (Fin (m' + 1) → Fin d)) inferInstance))

instance Dec0Rest1.instDecidableEq (d m' N' : ℕ) : DecidableEq (Dec0Rest1 d m' N') :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq (Fin (N' + 1) → Fin d))
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq (ZC d N'))
      (@instDecidableEqProd _ _ (inferInstance : DecidableEq (Fin (m' + 1) → Fin d)) inferInstance))

/-- Untouched registers `(Z_A, Zslot, (ℐ¹, O¹))` during the `U_B` step of `dec0`. -/
def Dec0Rest2 (d m' N' : ℕ) : Type :=
  ZC d m' × ZC d N' × ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d))

instance Dec0Rest2.instFintype (d m' N' : ℕ) : Fintype (Dec0Rest2 d m' N') :=
  @instFintypeProd _ _ (inferInstance : Fintype (ZC d m'))
    (@instFintypeProd _ _ (inferInstance : Fintype (ZC d N'))
      (@instFintypeProd _ _ (inferInstance : Fintype (Fin (m' + 1) → Fin d)) inferInstance))

instance Dec0Rest2.instDecidableEq (d m' N' : ℕ) : DecidableEq (Dec0Rest2 d m' N') :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq (ZC d m'))
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq (ZC d N'))
      (@instDecidableEqProd _ _ (inferInstance : DecidableEq (Fin (m' + 1) → Fin d)) inferInstance))

/-- Untouched registers `((ℐ¹, O¹), rawslot, Zslot)` during the `U_A` step of `dec1`. -/
def Dec1Rest (d m' N' : ℕ) : Type :=
  ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) ×
    ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) × ZC d N'

instance Dec1Rest.instFintype (d m' N' : ℕ) : Fintype (Dec1Rest d m' N') :=
  let hP : Fintype (Fin (m' + 1) → Fin d) := inferInstance
  @instFintypeProd _ _ (@instFintypeProd _ _ hP hP)
    (@instFintypeProd _ _ (inferInstance : Fintype ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)))
      (inferInstance : Fintype (ZC d N')))

instance Dec1Rest.instDecidableEq (d m' N' : ℕ) : DecidableEq (Dec1Rest d m' N') :=
  let hP : DecidableEq (Fin (m' + 1) → Fin d) := inferInstance
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ hP hP)
    (@instDecidableEqProd _ _
      (inferInstance : DecidableEq ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)))
      (inferInstance : DecidableEq (ZC d N')))

section RestAccessors
variable {d m' N' : ℕ}
def Mid2_1Rest.mk (z : ZC d N') (i1 o1 : Fin (m' + 1) → Fin d) : Mid2_1Rest d m' N' := (z, (i1, o1))
def Mid2_1Rest.zslot (r : Mid2_1Rest d m' N') : ZC d N' := Prod.fst r
def Mid2_1Rest.i1 (r : Mid2_1Rest d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd r)
def Mid2_1Rest.o1 (r : Mid2_1Rest d m' N') : Fin (m' + 1) → Fin d := Prod.snd (Prod.snd r)
theorem Mid2_1Rest.ext {r s : Mid2_1Rest d m' N'} (h1 : r.zslot = s.zslot) (h2 : r.i1 = s.i1)
    (h3 : r.o1 = s.o1) : r = s := Prod.ext h1 (Prod.ext h2 h3)

def Dec0Rest1.mk (oB : Fin (N' + 1) → Fin d) (z : ZC d N') (i1 o1 : Fin (m' + 1) → Fin d) :
    Dec0Rest1 d m' N' := (oB, z, (i1, o1))
def Dec0Rest1.oB (r : Dec0Rest1 d m' N') : Fin (N' + 1) → Fin d := Prod.fst r
def Dec0Rest1.zslot (r : Dec0Rest1 d m' N') : ZC d N' := Prod.fst (Prod.snd r)
def Dec0Rest1.i1 (r : Dec0Rest1 d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd (Prod.snd r))
def Dec0Rest1.o1 (r : Dec0Rest1 d m' N') : Fin (m' + 1) → Fin d := Prod.snd (Prod.snd (Prod.snd r))
theorem Dec0Rest1.ext {r s : Dec0Rest1 d m' N'} (h1 : r.oB = s.oB) (h2 : r.zslot = s.zslot)
    (h3 : r.i1 = s.i1) (h4 : r.o1 = s.o1) : r = s := Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

def Dec0Rest2.mk (zA : ZC d m') (z : ZC d N') (i1 o1 : Fin (m' + 1) → Fin d) :
    Dec0Rest2 d m' N' := (zA, z, (i1, o1))
def Dec0Rest2.zA (r : Dec0Rest2 d m' N') : ZC d m' := Prod.fst r
def Dec0Rest2.zslot (r : Dec0Rest2 d m' N') : ZC d N' := Prod.fst (Prod.snd r)
def Dec0Rest2.i1 (r : Dec0Rest2 d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.snd (Prod.snd r))
def Dec0Rest2.o1 (r : Dec0Rest2 d m' N') : Fin (m' + 1) → Fin d := Prod.snd (Prod.snd (Prod.snd r))
theorem Dec0Rest2.ext {r s : Dec0Rest2 d m' N'} (h1 : r.zA = s.zA) (h2 : r.zslot = s.zslot)
    (h3 : r.i1 = s.i1) (h4 : r.o1 = s.o1) : r = s := Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

def Dec1Rest.mk (i1 o1 : Fin (m' + 1) → Fin d)
    (raw : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)) (z : ZC d N') :
    Dec1Rest d m' N' := ((i1, o1), raw, z)
def Dec1Rest.i1 (r : Dec1Rest d m' N') : Fin (m' + 1) → Fin d := Prod.fst (Prod.fst r)
def Dec1Rest.o1 (r : Dec1Rest d m' N') : Fin (m' + 1) → Fin d := Prod.snd (Prod.fst r)
def Dec1Rest.raw (r : Dec1Rest d m' N') : (Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d) :=
  Prod.fst (Prod.snd r)
def Dec1Rest.zslot (r : Dec1Rest d m' N') : ZC d N' := Prod.snd (Prod.snd r)
theorem Dec1Rest.ext {r s : Dec1Rest d m' N'} (h1 : r.i1 = s.i1) (h2 : r.o1 = s.o1)
    (h3 : r.raw = s.raw) (h4 : r.zslot = s.zslot) : r = s :=
  Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
end RestAccessors

/-- Reorder `O¹ × (t, ℐ¹)` (`TBB1`) as `((t, ℐ¹), O¹)` (`AReg0`). -/
def b1ToA0 (d m' : ℕ) : TBB1 d m' ≃ AReg0 d m' := Equiv.prodComm _ _

/-- Pull the target out of `TBB1`: `O¹ × (t, ℐ¹) ≃ t × (ℐ¹, O¹)`. -/
def b1ToTFirst (d m' : ℕ) :
    TBB1 d m' ≃ Fin d × ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) where
  toFun p := (p.2.1, (p.2.2, p.1))
  invFun q := (q.2.2, (q.1, q.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group `TBB2` as `((AReg0 × ℐ^B) × O^B)` (for `mid1_0`). -/
def b2ToA0B (d m' N' : ℕ) :
    TBB2 d m' N' ≃ (AReg0 d m' × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d) where
  toFun p := ((((p.2.t, p.2.i1), p.2.o1), p.2.iB), p.1)
  invFun q := (q.2, TBW2Tail.mk q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
  left_inv p := Prod.ext rfl (TBW2Tail.mk_eta p.2)
  right_inv _ := rfl

/-- Group `TBB2` into `((t, ℐ^B), O^B)` next to `(ℐ¹, O¹)` (for `mid1_1` and `mid2_1`). -/
def b2ToBTFirst (d m' N' : ℕ) :
    TBB2 d m' N' ≃
      ((Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) ×
        ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) where
  toFun p := (((p.2.t, p.2.iB), p.1), (p.2.i1, p.2.o1))
  invFun q := (q.1.2, TBW2Tail.mk q.1.1.1 q.2.1 q.2.2 q.1.1.2)
  left_inv p := Prod.ext rfl (TBW2Tail.mk_eta p.2)
  right_inv _ := rfl

/-- Group `TBB2` into `t` next to `((ℐ¹, O¹), (ℐ^B, O^B))` (for `mid2_0`). -/
def b2ToMid2_0In (d m' N' : ℕ) :
    TBB2 d m' N' ≃
      Fin d × (((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) ×
        ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d))) where
  toFun p := (p.2.t, ((p.2.i1, p.2.o1), (p.2.iB, p.1)))
  invFun q := (q.2.2.2, TBW2Tail.mk q.1 q.2.1.1 q.2.1.2 q.2.2.1)
  left_inv p := Prod.ext rfl (TBW2Tail.mk_eta p.2)
  right_inv _ := rfl

/-- Post-`Ĵ₂` embedding of `mid2_0`: set `Zslot := z0 d N'`. -/
def mid2_0Embed (d m' N' : ℕ) [NeZero d]
    (p : AReg0 d m' × (((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) ×
      ((Fin (N' + 1) → Fin d) × (Fin (N' + 1) → Fin d)))) : TBB3 d m' N' :=
  (p.1.2, TBW3Tail.mk p.1.1.1 p.2.1.1 p.2.1.2 p.1.1.2 p.2.2 (z0 d N'))

theorem mid2_0Embed_injective (d m' N' : ℕ) [NeZero d] :
    Function.Injective (mid2_0Embed d m' N') := by
  rintro ⟨⟨⟨t₁, i2₁⟩, o2₁⟩, ⟨⟨i1₁, o1₁⟩, raw₁⟩⟩ ⟨⟨⟨t₂, i2₂⟩, o2₂⟩, ⟨⟨i1₂, o1₂⟩, raw₂⟩⟩ h
  simp only [mid2_0Embed, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext (congrArg TBW3Tail.t h.2) (congrArg TBW3Tail.i2 h.2)) h.1)
    (Prod.ext (Prod.ext (congrArg TBW3Tail.i1 h.2) (congrArg TBW3Tail.o1 h.2))
      (congrArg TBW3Tail.raw h.2))

/-- Regroup `((t', Z_B), (ℐ¹, O¹))` as `t' × Mid2_1Rest` (for `mid2_1`). -/
def mid2_1MidEquiv (d m' N' : ℕ) :
    (Fin d × ZC d N') × ((Fin (m' + 1) → Fin d) × (Fin (m' + 1) → Fin d)) ≃
      Fin d × Mid2_1Rest d m' N' where
  toFun p := (p.1.1, Mid2_1Rest.mk p.1.2 p.2.1 p.2.2)
  invFun q := ((q.1, q.2.zslot), (q.2.i1, q.2.o1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Post-`Ĵ₂` embedding of `mid2_1`: set `rawslot := blank d N'`. -/
def mid2_1Embed (d m' N' : ℕ) [NeZero d] (p : AReg0 d m' × Mid2_1Rest d m' N') : TBB3 d m' N' :=
  (p.1.2, TBW3Tail.mk p.1.1.1 p.2.i1 p.2.o1 p.1.1.2 (blank d N') p.2.zslot)

theorem mid2_1Embed_injective (d m' N' : ℕ) [NeZero d] :
    Function.Injective (mid2_1Embed d m' N') := by
  rintro ⟨⟨⟨t₁, i2₁⟩, o2₁⟩, r₁⟩ ⟨⟨⟨t₂, i2₂⟩, o2₂⟩, r₂⟩ h
  simp only [mid2_1Embed, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext (congrArg TBW3Tail.t h.2) (congrArg TBW3Tail.i2 h.2)) h.1)
    (Mid2_1Rest.ext (congrArg TBW3Tail.zslot h.2) (congrArg TBW3Tail.i1 h.2)
      (congrArg TBW3Tail.o1 h.2))

/-- Group `TBB3` into `(((t, ℐ²), O²), ℐ^B)` next to `Dec0Rest1` (input of `dec0Core`). -/
def b3ToDec0In (d m' N' : ℕ) :
    TBB3 d m' N' ≃ (AReg0 d m' × (Fin (N' + 1) → Fin d)) × Dec0Rest1 d m' N' where
  toFun p := ((((p.2.t, p.2.i2), p.1), p.2.raw.1), Dec0Rest1.mk p.2.raw.2 p.2.zslot p.2.i1 p.2.o1)
  invFun q := (q.1.1.2, TBW3Tail.mk q.1.1.1.1 q.2.i1 q.2.o1 q.1.1.1.2 (q.1.2, q.2.oB) q.2.zslot)
  left_inv p := Prod.ext rfl (TBW3Tail.mk_eta p.2)
  right_inv _ := rfl

/-- Regroup `(((t', Z_A), ℐ^B), Dec0Rest1)` into `(((t', ℐ^B), O^B), Dec0Rest2)` (for `dec0`). -/
def dec0MidEquiv (d m' N' : ℕ) :
    ((Fin d × ZC d m') × (Fin (N' + 1) → Fin d)) × Dec0Rest1 d m' N' ≃
      ((Fin d × (Fin (N' + 1) → Fin d)) × (Fin (N' + 1) → Fin d)) × Dec0Rest2 d m' N' where
  toFun p := (((p.1.1.1, p.1.2), p.2.oB), Dec0Rest2.mk p.1.1.2 p.2.zslot p.2.i1 p.2.o1)
  invFun q := (((q.1.1.1, q.2.zA), q.1.1.2), Dec0Rest1.mk q.1.2 q.2.zslot q.2.i1 q.2.o1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Post-`U_B` embedding of `dec0`: set `γ := blank d N'`. -/
def dec0Embed (d m' N' : ℕ) [NeZero d] (p : (Fin d × ZC d N') × Dec0Rest2 d m' N') :
    Fin d × TBJunk d m' N' :=
  (p.1.1, TBJunk.mk p.2.zA p.1.2 p.2.zslot (blank d N') p.2.i1 p.2.o1)

theorem dec0Embed_injective (d m' N' : ℕ) [NeZero d] :
    Function.Injective (dec0Embed d m' N') := by
  rintro ⟨⟨t₁, a₁⟩, r₁⟩ ⟨⟨t₂, a₂⟩, r₂⟩ h
  simp only [dec0Embed, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1 (congrArg TBJunk.alpha h.2))
    (Dec0Rest2.ext (congrArg TBJunk.zA h.2) (congrArg TBJunk.beta h.2)
      (congrArg TBJunk.i1 h.2) (congrArg TBJunk.o1 h.2))

/-- Group `TBB3` into `((t, ℐ²), O²)` next to `Dec1Rest` (for `U_A` in `dec1`). -/
def b3ToDec1In (d m' N' : ℕ) : TBB3 d m' N' ≃ AReg0 d m' × Dec1Rest d m' N' where
  toFun p := (((p.2.t, p.2.i2), p.1), Dec1Rest.mk p.2.i1 p.2.o1 p.2.raw p.2.zslot)
  invFun q := (q.1.2, TBW3Tail.mk q.1.1.1 q.2.i1 q.2.o1 q.1.1.2 q.2.raw q.2.zslot)
  left_inv p := Prod.ext rfl (TBW3Tail.mk_eta p.2)
  right_inv _ := rfl

/-- Post-`U_A` embedding of `dec1`: set `α := Zslot`, `β := z0 d N'`, `γ := rawslot`. -/
def dec1Embed (d m' N' : ℕ) [NeZero d] (p : (Fin d × ZC d m') × Dec1Rest d m' N') :
    Fin d × TBJunk d m' N' :=
  (p.1.1, TBJunk.mk p.1.2 p.2.zslot (z0 d N') p.2.raw p.2.i1 p.2.o1)

theorem dec1Embed_injective (d m' N' : ℕ) [NeZero d] :
    Function.Injective (dec1Embed d m' N') := by
  rintro ⟨⟨t₁, zA₁⟩, r₁⟩ ⟨⟨t₂, zA₂⟩, r₂⟩ h
  simp only [dec1Embed, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1 (congrArg TBJunk.zA h.2))
    (Dec1Rest.ext (congrArg TBJunk.i1 h.2) (congrArg TBJunk.o1 h.2)
      (congrArg TBJunk.gamma h.2) (congrArg TBJunk.alpha h.2))

end UBThreeBatchCircuitAux

end

end Indefinite.UB
