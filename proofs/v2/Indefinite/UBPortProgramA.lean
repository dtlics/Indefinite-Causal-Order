import Indefinite.TCFunCalc
import Indefinite.UBProdOp

/-!
# Port programs and their partial expectation (`UBPortProgramA`)

Upper-bound track, wave 2.  First part of the module `UBPortProgram`; consumers import
`Indefinite.UBPortProgram`, which imports this file and adds the retrieval map `R_C`, the Gram
operator `G_C` and the junk vector `λ_C` (UB A1, A1').

**Plan.**  Tier C outline, Part 5.5, row `UBPortProgram` ("port programs, retrieval map
`R_C`, Gram operator `G_C`"; imports `TCFunCalc`, `UBProdOp`).  Source plan
upper-bound outline, §5.2, module 7 (`PortData`, `progCalls`, `progHat`, `progT`, `expect`,
`expect_eq` (A0), `progT_isometry`), with the definitions D4 and D7 of §1.1 and the chain A0 of
§2.1.  The UB plan states A0 as `expect P Y = ptExp (rt * rt) Y` with `ptExp` from `UBSchur`,
which is not imported here: `expect` is defined directly as the partial expectation
`Tr_ℐ[(1 ⊗ σ_k) Y]`, and A0 is the statement that the paper's `T_C† Y T_C` equals it
(`progHat_expect`, `progT_expect`, `progT_expectExt`).

**Paper.**  Section 4.1 (`sections/ports.tex`, `sec:late-input`): "Let `T_C` append the `k` ports
and retained halves, including the environments in the analysis", "`E_C Y = T_C† Y T_C`".
Appendix G.1 (`sections/decoder.tex`, "Selecting one port coherently"): "prepare
`(σ_k^{1/2} ⊗ I)|Ω⟩^{⊗k}`, where `|Ω⟩ = ∑_i |i,i⟩` and `σ_k` is a full-rank state on the
retained halves `I_1, …, I_k`.  Send the other halves through `C`", and "Write
`E_C Y = T_C† Y T_C`.  If `Y` acts on the target, retained halves and any external registers,
this is partial expectation against `σ_k`".  The paper uses these identities without proof.

## Conventions (binding for `UBPortProgram`, `UBPortDecoder` and their consumers)

* `k = k' + 1 ≥ 1` ports.  The retained halves `ℐ` and the outgoing ports `𝒪` both have the
  basis `Fin (k' + 1) → Fin d`; the environments `ℰ` of the calls have the basis
  `Fin (k' + 1) → I` for a Kraus family `C : I → Matrix (Fin d) (Fin d) ℂ`, complete when
  `∑ i, (C i)ᴴ * C i = 1`.
* `PortData d k'` abstracts the square roots (UB §2.1): `rt = σ_k^{1/2}`, `irt = σ_k^{-1/2}` and
  `rt' = σ_{k-1}^{1/2}`, Hermitian, with `irt * rt = rt * irt = 1` and `Tr rt² = Tr rt'² = 1`.
  The Bell program (`UBBellProgram`) then needs no matrix square roots, and the middle program
  (`UBMiddleProgram`) supplies `cfc` square roots.  `σ_k = rt² = rtᴴ rt` is positive
  semidefinite automatically.  The paper's permutation invariance and marginal consistency are
  not needed for A0–A3 (UB D4).  For `d = 0` there is no port data (`Tr rt² = 0`).
* Register layout: `T̂_C = P.progHat` maps the target `Fin d` to `(Fin d × ℐ) × 𝒪`, and
  `T_C = P.progT C` maps it to `((Fin d × ℐ) × 𝒪) × ℰ`.  An operator `Y` on the target and the
  retained halves acts there as `Y ⊗ₖ 1_𝒪` and `(Y ⊗ₖ 1_𝒪) ⊗ₖ 1_ℰ`.  With external registers `X`
  (UB A3) the program is `T_C ⊗ₖ 1_X` and `Y` acts as `progLift I Y`.
* `progCalls ρ C x o e` is the amplitude of `|x⟩_ℐ |o⟩_𝒪 |e⟩_ℰ` in the `n`-port program
  `(ρ ⊗ 1)|Ω⟩^{⊗n}` after the calls, for any `n` and any matrix `ρ` (`ρ = rt` for `T_C`, and
  `ρ = rt'` for the junk vector of `UBPortProgram`).
* `P.expect Y = Tr_ℐ[(1 ⊗ σ_k) Y]` for `Y : Matrix (α' × ℐ) (α × ℐ) ℂ` (the retained halves last;
  `α = α' = Fin d` is the target, other choices carry further registers), and `P.expectExt Y` is
  the same for `Y : Matrix ((α' × ℐ) × X') ((α × ℐ) × X) ℂ` (the layout of `progLift`).
* Norms are the L2 operator norms of `TCOpNorm`; `≤` on square matrices is the Loewner order
  (`open scoped MatrixOrder`).

## Contents

* `PortData` with `sigma`, `sigma'` (`trace_sigma`, `sigma_eq_mul_conjTranspose`,
  `sigma_posSemidef`, `sigma'_posSemidef`, `sigma_isHermitian`);
* the program after the calls: `progCalls`; the slot contraction
  `sum_star_progCalls_mul_prodOp` (UB A0 step 1, A3 step 2), its Gram form
  `sum_star_progCalls_mul` (A0 steps 1–2) and the norm `sum_norm_sq_progCalls`,
  `PortData.progCalls_norm`;
* the program maps `progHat` (`T̂_C`) and `progT` (`T_C`), and `progT_apply_env` (the slice of
  `T_C` at the environments `e` is `(1 ⊗ ⊗_s C_{e s}) T̂_C`: the calls act on the ports only);
* the partial expectation `expect` with `expect_zero`, `expect_add`, `expect_sub`, `expect_smul`,
  `expect_one`, `expect_kronecker_one`, `expect_kronecker_one_mul`, `expect_mul_kronecker_one`,
  `expect_conjTranspose`, `expect_mono` (UB G2), `expect_posSemidef`; with external registers
  `expectExt` and `expectExt_kronecker`; the lift `progLift` with `progLift_mul` and
  `progLift_kronecker_one`;
* **A0**: `progHat_expect`, `progT_expect`, `progT_expectExt`; the isometries
  `progHat_isometry`, `progT_isometry` (UB module 7).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

variable {d k' : ℕ}

/-! ### Entrywise helpers (contracting a Kronecker factor `1`) -/

namespace UBPortProgramAux

theorem sum_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

theorem sum_one_kron_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (k : p) (i : m) (f : p × n → ℂ) :
    ∑ b : p × n, ((1 : Matrix p p ℂ) ⊗ₖ A) (k, i) b * f b = ∑ a, A i a * f (k, a) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro b hb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]

theorem sum_mul_kron_one {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, f b * (A ⊗ₖ (1 : Matrix p p ℂ)) b (i, k) = ∑ a, f (a, k) * A a i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero]

theorem sum_mul_one_kron {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (k : p) (i : m) (f : p × n → ℂ) :
    ∑ b : p × n, f b * ((1 : Matrix p p ℂ) ⊗ₖ A) b (k, i) = ∑ a, f (k, a) * A a i := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
  · intro b hb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, zero_mul, mul_zero]

theorem sum_star_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, star ((A ⊗ₖ (1 : Matrix p p ℂ)) b (i, k)) * f b =
      ∑ a, star (A a i) * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, star_zero, zero_mul]

theorem conjTranspose_mul_mul_apply {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix m l ℂ) (M : Matrix m n ℂ) (B : Matrix n p ℂ) (i : l) (j : p) :
    (Aᴴ * M * B) i j = ∑ a, star (A a i) * ∑ b, M a b * B b j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]

theorem sum_comm_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

end UBPortProgramAux

/-! ### Port data (UB D4) -/

/-- **UB D4, port data** for `k = k' + 1` ports: the square roots `rt = σ_k^{1/2}` and
`irt = σ_k^{-1/2}` of the state `σ_k` of the retained halves, and `rt' = σ_{k-1}^{1/2}` for the
state `σ_{k-1}` of `k'` of them (the paper's "full-rank state `σ_k`" and "marginal `σ_{k-1}`").
Only the listed identities are used (UB §2.1): `irt * rt = 1` cancels the factor `σ_k^{1/2}` of
the program (A1), `Tr σ_k = 1` normalizes the program (A0) and `Tr σ_{k-1} = 1` the junk state
(A1'). -/
structure PortData (d k' : ℕ) where
  /-- `σ_k^{1/2}`, on the `k = k' + 1` retained halves. -/
  rt : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ
  /-- `σ_k^{-1/2}`. -/
  irt : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ
  /-- `σ_{k-1}^{1/2}`, on `k'` retained halves. -/
  rt' : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ
  /-- `rt` is Hermitian. -/
  rt_herm : rt.IsHermitian
  /-- `irt` is Hermitian. -/
  irt_herm : irt.IsHermitian
  /-- `rt'` is Hermitian. -/
  rt'_herm : rt'.IsHermitian
  /-- `σ_k^{-1/2} σ_k^{1/2} = 1`. -/
  irt_rt : irt * rt = 1
  /-- `σ_k^{1/2} σ_k^{-1/2} = 1`. -/
  rt_irt : rt * irt = 1
  /-- `Tr σ_k = 1`. -/
  tr : (rt * rt).trace = 1
  /-- `Tr σ_{k-1} = 1`. -/
  tr' : (rt' * rt').trace = 1

namespace PortData

variable (P : PortData d k')

/-- `σ_k = rt²`, the state of the retained halves. -/
def sigma : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ :=
  P.rt * P.rt

/-- `σ_{k-1} = rt'²`, the state of the unused retained halves after a retrieval. -/
def sigma' : Matrix (Fin k' → Fin d) (Fin k' → Fin d) ℂ :=
  P.rt' * P.rt'

theorem trace_sigma : P.sigma.trace = 1 :=
  P.tr

theorem trace_sigma' : P.sigma'.trace = 1 :=
  P.tr'

/-- `σ_k = rt rtᴴ`. -/
theorem sigma_eq_mul_conjTranspose : P.sigma = P.rt * P.rtᴴ := by
  show P.rt * P.rt = P.rt * P.rtᴴ
  rw [P.rt_herm.eq]

theorem sigma_posSemidef : P.sigma.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P.rt
  rw [P.rt_herm.eq] at h
  exact h

theorem sigma'_posSemidef : P.sigma'.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P.rt'
  rw [P.rt'_herm.eq] at h
  exact h

theorem sigma_isHermitian : P.sigma.IsHermitian :=
  P.sigma_posSemidef.isHermitian

end PortData

/-! ### The program after the calls -/

/-- **UB §2.1, the program after the calls.**  The `n`-port program `(ρ ⊗ 1)|Ω⟩^{⊗n}` has the
amplitude `ρ x o''` at `|x⟩_ℐ |o''⟩_𝒪`.  Sending each port through `C` (Stinespring isometry
`V_C |b⟩ = ∑_{i, a} C i a b |a⟩|i⟩`) gives the amplitude
`progCalls ρ C x o e = ∑_{o''} (∏_s C (e s) (o s) (o'' s)) ρ x o''` at `|x⟩_ℐ |o⟩_𝒪 |e⟩_ℰ`. -/
def progCalls {n : ℕ} {I : Type*} (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (C : I → Matrix (Fin d) (Fin d) ℂ) (x o : Fin n → Fin d) (e : Fin n → I) : ℂ :=
  ∑ o'', prodOp (fun s => C (e s)) o o'' * ρ x o''

section Contraction

variable {n : ℕ} {I : Type*} [Fintype I]

/-- **The slot contraction** (UB A0 step 1, A3 step 2): contracting the ports and the
environments of the program after the calls against the calls returns the program,
`∑_{o, e} conj(progCalls ρ C x o e) (⊗_s C_{e s}) o w = conj(ρ x w)`, since `∑_i C_iᴴ C_i = 1`
in every slot (`prodOp_complete`).  In A3 it is applied to the `k'` unused ports, where it gives
the plan's `∑_{o_ŝ, e_ŝ} conj(progCalls'(x', o_ŝ, e_ŝ)) ∏_{r ≠ s} C(e_r)(o_r, w_r) = conj(rt' x' w)`. -/
theorem sum_star_progCalls_mul_prodOp (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) (x w : Fin n → Fin d) :
    ∑ o, ∑ e, star (progCalls ρ C x o e) * prodOp (fun s => C (e s)) o w = star (ρ x w) := by
  have hcomp := prodOp_complete (k := n) C hC
  have key : ∀ o'' : Fin n → Fin d, ∑ o : Fin n → Fin d, ∑ e : Fin n → I,
      star (prodOp (fun s => C (e s)) o o'') * prodOp (fun s => C (e s)) o w =
        (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) o'' w := by
    intro o''
    rw [Finset.sum_comm, ← hcomp, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  calc ∑ o, ∑ e, star (progCalls ρ C x o e) * prodOp (fun s => C (e s)) o w
      = ∑ o : Fin n → Fin d, ∑ e : Fin n → I, ∑ o'' : Fin n → Fin d, star (ρ x o'') *
          (star (prodOp (fun s => C (e s)) o o'') * prodOp (fun s => C (e s)) o w) := by
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
        rw [progCalls, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun o'' _ => ?_
        rw [star_mul']
        ring
    _ = ∑ o'' : Fin n → Fin d, ∑ o : Fin n → Fin d, ∑ e : Fin n → I, star (ρ x o'') *
          (star (prodOp (fun s => C (e s)) o o'') * prodOp (fun s => C (e s)) o w) := by
        exact UBPortProgramAux.sum_comm_three _
    _ = ∑ o'', star (ρ x o'') * (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) o'' w := by
        refine Finset.sum_congr rfl fun o'' _ => ?_
        rw [← key o'', Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
    _ = star (ρ x w) := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]

/-- **UB A0, steps 1–2**: the program after the calls has the Gram matrix of the program,
`∑_{o, e} conj(progCalls ρ C x₁ o e) progCalls ρ C x₂ o e = (ρ ρᴴ) x₂ x₁` (the calls are an
isometry on the ports). -/
theorem sum_star_progCalls_mul (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) (x₁ x₂ : Fin n → Fin d) :
    ∑ o, ∑ e, star (progCalls ρ C x₁ o e) * progCalls ρ C x₂ o e = (ρ * ρᴴ) x₂ x₁ := by
  calc ∑ o, ∑ e, star (progCalls ρ C x₁ o e) * progCalls ρ C x₂ o e
      = ∑ o, ∑ e, ∑ w, star (progCalls ρ C x₁ o e) * prodOp (fun s => C (e s)) o w *
          ρ x₂ w := by
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
        have h2 : progCalls ρ C x₂ o e = ∑ w, prodOp (fun s => C (e s)) o w * ρ x₂ w := rfl
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ w, ∑ o, ∑ e, star (progCalls ρ C x₁ o e) * prodOp (fun s => C (e s)) o w *
          ρ x₂ w := UBPortProgramAux.sum_comm_three _
    _ = ∑ w, star (ρ x₁ w) * ρ x₂ w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← sum_star_progCalls_mul_prodOp ρ hC x₁ w, Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_mul]
    _ = (ρ * ρᴴ) x₂ x₁ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.conjTranspose_apply, mul_comm]

/-- The squared norm of the program after the calls is `Tr ρρᴴ`. -/
theorem sum_norm_sq_progCalls (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    ∑ x, ∑ o, ∑ e, ‖progCalls ρ C x o e‖ ^ 2 = (ρ * ρᴴ).trace.re := by
  have h2 : ∀ x, ∑ o, ∑ e, ‖progCalls ρ C x o e‖ ^ 2 = ((ρ * ρᴴ) x x).re := by
    intro x
    rw [← sum_star_progCalls_mul ρ hC x x, Complex.re_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

end Contraction

/-- **UB A0, corollary**: the program after the calls is a unit vector,
`∑_{x, o, e} |progCalls rt C x o e|² = Tr σ_k = 1` (the unit vectors of the projection lemma,
UB §2.9, are built from it). -/
theorem PortData.progCalls_norm (P : PortData d k') {I : Type*} [Fintype I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    ∑ x, ∑ o, ∑ e, ‖progCalls P.rt C x o e‖ ^ 2 = 1 := by
  rw [sum_norm_sq_progCalls P.rt hC, ← P.sigma_eq_mul_conjTranspose, P.trace_sigma,
    Complex.one_re]

/-! ### The program maps `T̂_C` and `T_C` (UB D4) -/

namespace PortData

variable (P : PortData d k')

/-- **UB D4, `T̂_C`** (prepare): `ψ ↦ ψ ⊗ (rt ⊗ 1)|Ω⟩^{⊗k}`, from the target to
`(target × ℐ) × 𝒪`; `T̂_C ((t', x), o) t = δ_{t' t} rt x o`. -/
def progHat : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) (Fin d) ℂ :=
  Matrix.of fun q t => if q.1.1 = t then P.rt q.1.2 q.2 else 0

@[simp] theorem progHat_apply (t' : Fin d) (x o : Fin (k' + 1) → Fin d) (t : Fin d) :
    P.progHat ((t', x), o) t = if t' = t then P.rt x o else 0 :=
  rfl

/-- **UB D4, `T_C`** (prepare and call): append the program and send its ports through `k` calls
to `C`, keeping the environments; from the target to `((target × ℐ) × 𝒪) × ℰ`,
`T_C (((t', x), o), e) t = δ_{t' t} progCalls rt C x o e`. -/
def progT {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → I))
      (Fin d) ℂ :=
  Matrix.of fun q t => if q.1.1.1 = t then progCalls P.rt C q.1.1.2 q.1.2 q.2 else 0

@[simp] theorem progT_apply {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (t' : Fin d)
    (x o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) (t : Fin d) :
    P.progT C (((t', x), o), e) t = if t' = t then progCalls P.rt C x o e else 0 :=
  rfl

/-- **The calls act on the ports only**: the slice of `T_C` at the environments `e` is
`(1 ⊗ (⊗_s C_{e s})) T̂_C`, so the calls commute with every operator on the target and the
retained halves.  With `TC.krausOf` this reads
`krausOf (P.progT C) e = (1 ⊗ₖ prodOp (C ∘ e)) * P.progHat`. -/
theorem progT_apply_env {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ)
    (q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) (e : Fin (k' + 1) → I)
    (t : Fin d) :
    P.progT C (q, e) t =
      (((1 : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) ⊗ₖ
        prodOp fun s => C (e s)) * P.progHat) q t := by
  obtain ⟨⟨t', x⟩, o⟩ := q
  rw [Matrix.mul_apply, UBPortProgramAux.sum_one_kron_mul, progT_apply]
  simp only [progHat_apply]
  by_cases h : t' = t
  · simp only [if_pos h, progCalls]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

/-! ### The partial expectation (UB D7) -/

/-- **UB D7, A0.**  The partial expectation against `σ_k`, `E_C Y = Tr_ℐ[(1 ⊗ σ_k) Y]`:
`(E_C Y) a' a = ∑_{x₁, x₂} σ_k x₂ x₁ · Y (a', x₁) (a, x₂)` for `Y` from `α × ℐ` to `α' × ℐ` (the
retained halves last; `α = α' = Fin d` is the target).  By `progHat_expect` and `progT_expect` it
is the paper's `E_C Y = T_C† Y T_C`, which therefore does not depend on `C`. -/
def expect {α α' : Type*}
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    Matrix α' α ℂ :=
  Matrix.of fun a' a => ∑ x₁, ∑ x₂, P.sigma x₂ x₁ * Y (a', x₁) (a, x₂)

theorem expect_apply {α α' : Type*}
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) (a' : α') (a : α) :
    P.expect Y a' a = ∑ x₁, ∑ x₂, P.sigma x₂ x₁ * Y (a', x₁) (a, x₂) :=
  rfl

/-- **UB D7 with external registers** (UB A3): `E_C Y = Tr_ℐ[(1 ⊗ σ_k) Y]` for `Y` from
`(α × ℐ) × X` to `(α' × ℐ) × X'`, with values in `Matrix (α' × X') (α × X) ℂ`.  This is the layout
of `progLift` (`progT_expectExt`). -/
def expectExt {α α' X X' : Type*}
    (Y : Matrix ((α' × (Fin (k' + 1) → Fin d)) × X') ((α × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    Matrix (α' × X') (α × X) ℂ :=
  Matrix.of fun p q => ∑ x₁, ∑ x₂, P.sigma x₂ x₁ * Y ((p.1, x₁), p.2) ((q.1, x₂), q.2)

theorem expectExt_apply {α α' X X' : Type*}
    (Y : Matrix ((α' × (Fin (k' + 1) → Fin d)) × X') ((α × (Fin (k' + 1) → Fin d)) × X) ℂ)
    (a' : α') (ξ' : X') (a : α) (ξ : X) :
    P.expectExt Y (a', ξ') (a, ξ) = ∑ x₁, ∑ x₂, P.sigma x₂ x₁ * Y ((a', x₁), ξ') ((a, x₂), ξ) :=
  rfl

/-- The prepare map with an arbitrary first register `α` (for `α = Fin d` it is `progHat`). -/
private def hatGen (α : Type*) [DecidableEq α] :
    Matrix ((α × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) α ℂ :=
  Matrix.of fun q a => if q.1.1 = a then P.rt q.1.2 q.2 else 0

private theorem hatGen_apply {α : Type*} [DecidableEq α] (b : α) (x o : Fin (k' + 1) → Fin d)
    (a : α) : P.hatGen α ((b, x), o) a = if b = a then P.rt x o else 0 :=
  rfl

private theorem sum_star_hatGen_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (g : (α × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d) → ℂ) :
    ∑ q, star (P.hatGen α q a) * g q = ∑ x, ∑ o, star (P.rt x o) * g ((a, x), o) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single a]
  · simp only [hatGen_apply, if_true]
  · intro b hb
    simp only [hatGen_apply, if_neg hb, star_zero, zero_mul, Finset.sum_const_zero]

private theorem sum_mul_hatGen {α : Type*} [Fintype α] [DecidableEq α]
    (o : Fin (k' + 1) → Fin d) (a : α) (f : α × (Fin (k' + 1) → Fin d) → ℂ) :
    ∑ p, f p * P.hatGen α (p, o) a = ∑ x, f (a, x) * P.rt x o := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single a]
  · simp only [hatGen_apply, if_true]
  · intro b hb
    simp only [hatGen_apply, if_neg hb, mul_zero, Finset.sum_const_zero]

/-- A0 for the prepare map with an arbitrary first register. -/
private theorem hatGen_expect {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α']
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    (P.hatGen α')ᴴ * (Y ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) *
      P.hatGen α = P.expect Y := by
  ext a' a
  rw [UBPortProgramAux.conjTranspose_mul_mul_apply, sum_star_hatGen_mul, expect_apply]
  simp only [UBPortProgramAux.sum_kron_one_mul, sum_mul_hatGen]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  calc ∑ o, star (P.rt x₁ o) * ∑ x₂, Y (a', x₁) (a, x₂) * P.rt x₂ o
      = ∑ o, ∑ x₂, Y (a', x₁) (a, x₂) * (P.rt x₂ o * star (P.rt x₁ o)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        ring
    _ = ∑ x₂, ∑ o, Y (a', x₁) (a, x₂) * (P.rt x₂ o * star (P.rt x₁ o)) := Finset.sum_comm
    _ = ∑ x₂, P.sigma x₂ x₁ * Y (a', x₁) (a, x₂) := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← Finset.mul_sum, mul_comm, P.sigma_eq_mul_conjTranspose, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]

section ExpectAlgebra

variable {α α' : Type*}

@[simp] theorem expect_zero :
    P.expect (0 : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) = 0 := by
  ext a' a
  simp [expect_apply]

theorem expect_add (Y Y' : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect (Y + Y') = P.expect Y + P.expect Y' := by
  ext a' a
  simp only [expect_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem expect_sub (Y Y' : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect (Y - Y') = P.expect Y - P.expect Y' := by
  ext a' a
  simp only [expect_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem expect_smul (c : ℂ)
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect (c • Y) = c • P.expect Y := by
  ext a' a
  simp only [expect_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  ring

/-- `E_C (K ⊗ 1_ℐ) = K`: an operator on the target-side registers alone is not changed
(`Tr σ_k = 1`). -/
theorem expect_kronecker_one (K : Matrix α' α ℂ) :
    P.expect (K ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) = K := by
  ext a' a
  rw [expect_apply]
  have h : ∀ x₁ : Fin (k' + 1) → Fin d, ∑ x₂, P.sigma x₂ x₁ *
      (K ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) (a', x₁) (a, x₂) =
      P.sigma x₁ x₁ * K a' a := by
    intro x₁
    rw [Fintype.sum_eq_single x₁]
    · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro x₂ hx
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hx), mul_zero, mul_zero]
  have ht : ∑ x, P.sigma x x = 1 := P.trace_sigma
  calc _ = ∑ x₁, P.sigma x₁ x₁ * K a' a := Finset.sum_congr rfl fun x₁ _ => h x₁
    _ = K a' a := by rw [← Finset.sum_mul, ht, one_mul]

/-- `E_C 1 = 1` (`Tr σ_k = 1`). -/
theorem expect_one [DecidableEq α] :
    P.expect (1 : Matrix (α × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) = 1 := by
  rw [← Matrix.one_kronecker_one, expect_kronecker_one]

/-- `E_C ((K ⊗ 1_ℐ) Y) = K E_C Y` (for instance `E_B[(B_j ⊗ 1) Y] = B_j E_B Y`). -/
theorem expect_kronecker_one_mul {β : Type*} [Fintype α'] (K : Matrix β α' ℂ)
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    P.expect ((K ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) * Y) =
      K * P.expect Y := by
  ext b a
  simp only [expect_apply, Matrix.mul_apply, UBPortProgramAux.sum_kron_one_mul, Finset.mul_sum]
  rw [UBPortProgramAux.sum_comm_three]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun x₂ _ => ?_
  ring

/-- `E_C (Y (K ⊗ 1_ℐ)) = (E_C Y) K` (for instance `E_B[√G_B (A_i ⊗ 1)] = (E_B √G_B) A_i`,
UB §2.10). -/
theorem expect_mul_kronecker_one {β : Type*} [Fintype α]
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ)
    (K : Matrix α β ℂ) :
    P.expect (Y * (K ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ))) =
      P.expect Y * K := by
  ext a' b
  simp only [expect_apply, Matrix.mul_apply, UBPortProgramAux.sum_mul_kron_one, Finset.mul_sum,
    Finset.sum_mul]
  rw [UBPortProgramAux.sum_comm_three]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun x₂ _ => ?_
  ring

/-- `(E_C Y)ᴴ = E_C Yᴴ` (`σ_k` is Hermitian). -/
theorem expect_conjTranspose
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ) :
    (P.expect Y)ᴴ = P.expect Yᴴ := by
  ext a a'
  rw [Matrix.conjTranspose_apply, expect_apply, expect_apply, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [star_mul', Matrix.conjTranspose_apply, P.sigma_isHermitian.apply]

/-- **UB G2 (positivity)**: a positive semidefinite `Y` has a positive semidefinite partial
expectation, since `E_C Y = ∑_o V_oᴴ Y V_o` with `V_o = 1 ⊗ |rt(·, o)⟩` (UB L7: `γ ≥ 0`). -/
theorem expect_posSemidef [Fintype α]
    {Y : Matrix (α × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ}
    (hY : Y.PosSemidef) : (P.expect Y).PosSemidef := by
  classical
  rw [← P.hatGen_expect Y]
  exact (hY.kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same _

/-- **UB G2 (the partial expectation is monotone)**: `Y ≤ Y'` gives `E_C Y ≤ E_C Y'` (used for
`(√G − 1)² ⪯ (G − 1)²` in L7, L8, and for the moment bounds of `UBMoments`). -/
theorem expect_mono [Fintype α]
    {Y Y' : Matrix (α × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ} (h : Y ≤ Y') :
    P.expect Y ≤ P.expect Y' := by
  rw [Matrix.le_iff] at h ⊢
  rw [← expect_sub]
  exact P.expect_posSemidef h

/-- External registers that are not touched factor out: `E_C (Y ⊗ Z) = E_C Y ⊗ Z`. -/
theorem expectExt_kronecker {X X' : Type*}
    (Y : Matrix (α' × (Fin (k' + 1) → Fin d)) (α × (Fin (k' + 1) → Fin d)) ℂ)
    (Z : Matrix X' X ℂ) :
    P.expectExt (Y ⊗ₖ Z) = P.expect Y ⊗ₖ Z := by
  ext ⟨a', ξ'⟩ ⟨a, ξ⟩
  simp only [expectExt_apply, expect_apply, Matrix.kronecker_apply, Finset.sum_mul, mul_assoc]

end ExpectAlgebra

end PortData

/-! ### Operators on the target, the retained halves and external registers (UB A3) -/

/-- **UB D7, A3.**  An operator `Y` from `(target × ℐ) × X` to `(target × ℐ) × X'` ("`Y` acts on
the target, retained halves and any external registers"), extended by the identity on the ports
`𝒪` and the environments `ℰ = Fin (k' + 1) → I`, in the layout of `T_C ⊗ₖ 1_X`:
`(((target × ℐ) × 𝒪) × ℰ) × X`.  `I` is explicit because `Y` does not determine it. -/
def progLift (I : Type*) [DecidableEq I] {X X' : Type*}
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    Matrix ((((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → I)) × X')
      ((((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → I)) × X)
      ℂ :=
  Matrix.of fun p q =>
    if p.1.1.2 = q.1.1.2 ∧ p.1.2 = q.1.2 then Y (p.1.1.1, p.2) (q.1.1.1, q.2) else 0

@[simp] theorem progLift_apply (I : Type*) [DecidableEq I] {X X' : Type*}
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ)
    (t' : Fin d) (x' o' : Fin (k' + 1) → Fin d) (e' : Fin (k' + 1) → I) (ξ' : X')
    (t : Fin d) (x o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) (ξ : X) :
    progLift I Y ((((t', x'), o'), e'), ξ') ((((t, x), o), e), ξ) =
      if o' = o ∧ e' = e then Y ((t', x'), ξ') ((t, x), ξ) else 0 :=
  rfl

/-- Reorder `(A × X) × (O × E)` as `((A × O) × E) × X` (the layout of `progLift`). -/
private def liftEquiv (A O E X : Type*) : (A × X) × (O × E) ≃ ((A × O) × E) × X where
  toFun p := (((p.1.1, p.2.1), p.2.2), p.1.2)
  invFun q := ((q.1.1.1, q.2), (q.1.1.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem liftEquiv_symm_apply (A O E X : Type*) (q : ((A × O) × E) × X) :
    (liftEquiv A O E X).symm q = ((q.1.1.1, q.2), (q.1.1.2, q.1.2)) :=
  rfl

/-- `progLift` is a reindexed `Y ⊗ₖ 1_{𝒪ℰ}`. -/
private theorem progLift_eq_submatrix (I : Type*) [DecidableEq I] {X X' : Type*}
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    progLift I Y =
      (Y ⊗ₖ (1 : Matrix ((Fin (k' + 1) → Fin d) × (Fin (k' + 1) → I))
        ((Fin (k' + 1) → Fin d) × (Fin (k' + 1) → I)) ℂ)).submatrix
        (liftEquiv (Fin d × (Fin (k' + 1) → Fin d)) (Fin (k' + 1) → Fin d) (Fin (k' + 1) → I)
          X').symm
        (liftEquiv (Fin d × (Fin (k' + 1) → Fin d)) (Fin (k' + 1) → Fin d) (Fin (k' + 1) → I)
          X).symm := by
  ext ⟨⟨⟨⟨t', x'⟩, o'⟩, e'⟩, ξ'⟩ ⟨⟨⟨⟨t, x⟩, o⟩, e⟩, ξ⟩
  simp only [progLift_apply, Matrix.submatrix_apply, liftEquiv_symm_apply, Matrix.kronecker_apply]
  by_cases ho : o' = o <;> by_cases he : e' = e <;> simp [ho, he, Matrix.one_apply]

/-- `progLift` is multiplicative. -/
theorem progLift_mul (I : Type*) [Fintype I] [DecidableEq I] {X X' X'' : Type*} [Fintype X']
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X'') ((Fin d × (Fin (k' + 1) → Fin d)) × X') ℂ)
    (Y' : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    progLift I Y * progLift I Y' = progLift I (Y * Y') := by
  rw [progLift_eq_submatrix, progLift_eq_submatrix, progLift_eq_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- An operator on the target and the retained halves alone, lifted: `progLift I (K ⊗ 1_X)` is
`((K ⊗ 1_𝒪) ⊗ 1_ℰ) ⊗ 1_X` (for instance `K = √G_C` in A3). -/
theorem progLift_kronecker_one (I : Type*) [DecidableEq I] {X : Type*} [DecidableEq X]
    (K : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) :
    progLift I (K ⊗ₖ (1 : Matrix X X ℂ)) =
      ((K ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) ⊗ₖ (1 : Matrix X X ℂ) := by
  ext ⟨⟨⟨⟨t', x'⟩, o'⟩, e'⟩, ξ'⟩ ⟨⟨⟨⟨t, x⟩, o⟩, e⟩, ξ⟩
  simp only [progLift_apply, Matrix.kronecker_apply]
  by_cases ho : o' = o <;> by_cases he : e' = e <;> simp [ho, he, Matrix.one_apply]

/-! ### A0: the partial expectation is `T_C† Y T_C` -/

namespace PortData

variable (P : PortData d k')

private theorem sum_star_progT_mul {I : Type*} [Fintype I] (C : I → Matrix (Fin d) (Fin d) ℂ)
    (t' : Fin d)
    (g : ((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → I) → ℂ) :
    ∑ q, star (P.progT C q t') * g q =
      ∑ x, ∑ o, ∑ e, star (progCalls P.rt C x o e) * g (((t', x), o), e) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_eq_single t']
  · simp only [progT_apply, if_true]
  · intro b hb
    simp only [progT_apply, if_neg hb, star_zero, zero_mul, Finset.sum_const_zero]

private theorem sum_mul_progT_slice {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ)
    (o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) (t : Fin d)
    (f : Fin d × (Fin (k' + 1) → Fin d) → ℂ) :
    ∑ p, f p * P.progT C ((p, o), e) t = ∑ x, f (t, x) * progCalls P.rt C x o e := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single t]
  · simp only [progT_apply, if_true]
  · intro b hb
    simp only [progT_apply, if_neg hb, mul_zero, Finset.sum_const_zero]

private theorem sum_star_progCalls_mul_sum {I : Type*} [Fintype I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1)
    (x₁ : Fin (k' + 1) → Fin d) (Z : (Fin (k' + 1) → Fin d) → ℂ) :
    ∑ o, ∑ e, star (progCalls P.rt C x₁ o e) * ∑ x₂, Z x₂ * progCalls P.rt C x₂ o e =
      ∑ x₂, P.sigma x₂ x₁ * Z x₂ := by
  calc ∑ o, ∑ e, star (progCalls P.rt C x₁ o e) * ∑ x₂, Z x₂ * progCalls P.rt C x₂ o e
      = ∑ o, ∑ e, ∑ x₂, Z x₂ * (star (progCalls P.rt C x₁ o e) * progCalls P.rt C x₂ o e) := by
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        ring
    _ = ∑ x₂, ∑ o, ∑ e, Z x₂ * (star (progCalls P.rt C x₁ o e) * progCalls P.rt C x₂ o e) :=
        UBPortProgramAux.sum_comm_three _
    _ = ∑ x₂, P.sigma x₂ x₁ * Z x₂ := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        simp only [← Finset.mul_sum]
        rw [sum_star_progCalls_mul P.rt hC x₁ x₂, ← P.sigma_eq_mul_conjTranspose, mul_comm]

private theorem sum_progLift_mul_progT {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) {X X' : Type*}
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ)
    (t' : Fin d) (x o : Fin (k' + 1) → Fin d) (e : Fin (k' + 1) → I) (ξ' : X') (t : Fin d)
    (ξ : X) :
    ∑ q, progLift I Y ((((t', x), o), e), ξ') (q, ξ) * P.progT C q t =
      ∑ x₂, Y ((t', x), ξ') ((t, x₂), ξ) * progCalls P.rt C x₂ o e := by
  have h : ∀ p₂ : Fin d × (Fin (k' + 1) → Fin d),
      ∑ o₂, ∑ e₂, progLift I Y ((((t', x), o), e), ξ') (((p₂, o₂), e₂), ξ) *
        P.progT C ((p₂, o₂), e₂) t = Y ((t', x), ξ') (p₂, ξ) * P.progT C ((p₂, o), e) t := by
    rintro ⟨t₂, x₂⟩
    rw [Fintype.sum_eq_single o]
    · rw [Fintype.sum_eq_single e]
      · simp only [progLift_apply, and_self, if_true]
      · intro e₂ he
        simp only [progLift_apply, Ne.symm he, and_false, if_false, zero_mul]
    · intro o₂ ho
      refine Finset.sum_eq_zero fun e₂ _ => ?_
      simp only [progLift_apply, Ne.symm ho, false_and, if_false, zero_mul]
  calc ∑ q, progLift I Y ((((t', x), o), e), ξ') (q, ξ) * P.progT C q t
      = ∑ p₂, ∑ o₂, ∑ e₂, progLift I Y ((((t', x), o), e), ξ') (((p₂, o₂), e₂), ξ) *
          P.progT C ((p₂, o₂), e₂) t := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    _ = ∑ p₂, Y ((t', x), ξ') (p₂, ξ) * P.progT C ((p₂, o), e) t :=
        Finset.sum_congr rfl fun p₂ _ => h p₂
    _ = ∑ x₂, Y ((t', x), ξ') ((t, x₂), ξ) * progCalls P.rt C x₂ o e :=
        P.sum_mul_progT_slice C o e t fun p₂ => Y ((t', x), ξ') (p₂, ξ)

/-- **UB A0 (prepare only)**: `T̂_C† (Y ⊗ 1_𝒪) T̂_C = E_C Y`. -/
theorem progHat_expect
    (Y : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) :
    P.progHatᴴ * (Y ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) *
      P.progHat = P.expect Y := by
  have h : P.progHat = P.hatGen (Fin d) := rfl
  rw [h]
  exact P.hatGen_expect Y

/-- **UB A0** (Appendix G.1: "Write `E_C Y = T_C† Y T_C`.  If `Y` acts on the target, retained
halves …, this is partial expectation against `σ_k`"): `T_C† ((Y ⊗ 1_𝒪) ⊗ 1_ℰ) T_C = E_C Y`
for every complete Kraus family `C`. -/
theorem progT_expect {I : Type*} [Fintype I] [DecidableEq I] {C : I → Matrix (Fin d) (Fin d) ℂ}
    (hC : ∑ i, (C i)ᴴ * C i = 1)
    (Y : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) :
    (P.progT C)ᴴ * ((Y ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
      (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C = P.expect Y := by
  ext t' t
  rw [UBPortProgramAux.conjTranspose_mul_mul_apply, sum_star_progT_mul, expect_apply]
  simp only [UBPortProgramAux.sum_kron_one_mul, sum_mul_progT_slice]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  exact P.sum_star_progCalls_mul_sum hC x₁ fun x₂ => Y (t', x₁) (t, x₂)

/-- **UB A0 with external registers** (D7; the last step of A3 in `UBPortDecoder`):
`(T_C ⊗ 1_{X'})† (Y ⊗ 1_{𝒪ℰ}) (T_C ⊗ 1_X) = E_C Y` for `Y` on the target, the retained halves and
external registers. -/
theorem progT_expectExt {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1)
    {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    (P.progT C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) =
      P.expectExt Y := by
  ext ⟨t', ξ'⟩ ⟨t, ξ⟩
  rw [UBPortProgramAux.conjTranspose_mul_mul_apply, UBPortProgramAux.sum_star_kron_one_mul,
    sum_star_progT_mul, expectExt_apply]
  simp only [UBPortProgramAux.sum_mul_kron_one, sum_progLift_mul_progT]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  exact P.sum_star_progCalls_mul_sum hC x₁ fun x₂ => Y ((t', x₁), ξ') ((t, x₂), ξ)

/-- `T̂_C` is an isometry. -/
theorem progHat_isometry : P.progHatᴴ * P.progHat = 1 := by
  have h := P.progHat_expect 1
  rwa [Matrix.one_kronecker_one, Matrix.mul_one, expect_one] at h

/-- **UB module 7, `progT_isometry`**: `T_C` is an isometry for every complete Kraus family. -/
theorem progT_isometry {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    (P.progT C)ᴴ * P.progT C = 1 := by
  have h := P.progT_expect hC 1
  rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, expect_one] at h

end PortData

end

end Indefinite.UB
