import Indefinite.LCPurifiedA

/-!
# Lower core: the purified model (`LCPurified`)

The runs of a fixed-schedule protocol in the purified model, the isometry (H1) and the
purification theorem (H0).  The configuration spaces and the operators (`Omega`, `slotOp`,
`blankProj`, `midOp`, `postOp`, `initVec`, `traceOutEnvJunk`, `outRefOp`) are in `LCPurifiedA`,
which this file imports.

**Paper.**  Section 1 (`intro.tex`, `sec:model`): for lower bounds a circuit is a fixed sequence
of isometries between calls to the boxes, and "we purify the circuit by saving all measurement
outcomes"; the circuit has no access to the boxes' environments.  The purified output `v` of an
input `ψ` keeps the label of every call in an environment register; tracing out these registers
(and the discarded junk of `post`) gives back the channel of the circuit (`purification`), and `v`
has the norm of `ψ` (`final_norm`).  Section 3 (`lower.tex`, `sec:causal`: "cancel backwards")
and Appendix B (`force.tex`, `app:variation`: "all operations after the last insertion cancel")
compute expectations in `v`; the cancellations are `LCHistory`.

**Plan.**  Tier C outline Part 5.2 (row `LCPurified`: `Omega` uses `TC.Env`; `slotOp`,
`history`, `final`, `purification`), 3.3 and R11 (the purified model is LC's; LApp's
`LAppPurified` maps here).  Source: lower-bound outline D5 (purified model), 2.B (H0
purification, H1 isometry) and §5.3 entry `LCPurified`.

## Contents

* `historyWith P S ψ t`: the run with slot operators `S j` (`v(0) = initVec ψ`,
  `v(t+1) = midOp t (S t v(t))`), and `finalWith P S ψ = postOp (historyWith P S ψ P.L)`;
  `historyWith_congr` (`v(t)` only sees the slots `j < t`); linearity in the input (`historyWith_add`, `historyWith_smul`, `finalWith_add`,
  `finalWith_smul`, the linear map `finalLin P S`).
* `history P VA VB ψ t = historyWith P (slotOp P R VA VB) ψ t` (D5's `v(t)`) and
  `final P VA VB ψ` (D5's `v`); recursion lemmas `history_zero`, `history_succ`,
  `history_succ_of_le`, `history_of_le`, `final_def`.
* Supports: `history_blank` (registers `j ≥ t` of `v(t)` are blank), `history_filled`
  (registers `j < t` are filled), `blankProj_mulVec_history`, `final_apply_of_eq_none`.
* Amplitudes: `history_apply_prefixEnv` (`v(t)` on the environment `prefixEnv e t` is the prefix
  operator `P.prefixOp … e t * P.pre` applied to `ψ`) and `final_apply_some` (`v` on a filled
  environment is the Kraus operator `P.kraus … (e, z)` applied to `ψ`).
* H1: `history_inner`, `final_inner`, `final_norm`.
* H0: `traceOutEnvJunk_final` (path expansion, no completeness needed), `purification`, and
  `expect_final : ⟨v, (O ⊗ 1) v⟩ = Tr (O · (P.channel ⊗ id_R)(|ψ⟩⟨ψ|))`.

## Conventions

* As in `LCPurifiedA`: vectors are functions `Ω → ℂ`, inner products `star v ⬝ᵥ w`; boxes are
  Stinespring isometries `VA`, `VB` with Kraus operators `TC.krausOf VA`, `TC.krausOf VB`.
* Squared norms are sums `∑ ω, ‖v ω‖ ^ 2` (the norm of the type `Ω → ℂ` is the sup norm), as in
  `LCResponse`.
* `history` and `historyWith` recurse on `t : ℕ` and are constant for `t ≥ P.L`, as
  `TC.Protocol.prefixOp`; slot `t` (`t < P.L`) acts in the step from `t` to `t + 1`.

## Deviations from the plans

* `history ψ t` has no argument `t ≤ P.L` (it is constant for `t ≥ P.L`: `history_of_le`).
* `final_norm` (`‖final ψ‖ = ‖ψ‖`) is stated with sums of squares; `history_blank` is stated
  pointwise (`history ψ t ω = 0` if `t ≤ j` and register `j` of `ω` is filled).
* Added: `historyWith`, `finalWith`, `finalLin` (runs with arbitrary slot operators: `LCHistory`'s
  `runWith ins ψ = finalWith P (fun j => (ins j).getD (slotOp P R VA VB j)) ψ`, and the product
  rule of `LCBackward`), `history_filled`, the amplitude lemmas, `history_inner`, `final_inner`,
  `traceOutEnvJunk_final` and `expect_final`.

## Use by later modules

* `LCHistory`: `runWith` via `finalWith`; `CenteredIns j E := (slotOp P R VA VB j)ᴴ * E = 0`;
  H2 and C24 use `historyWith_succ`, `slotOp_adj_mul`, `blankProj_mulVec_history`,
  `slotOp_mul_blankProj`, `midOp_isometry`, `postOp_isometry`.
* `LCErrorTests`: `purification`, `expect_final` (with `outRefOp`), `final_norm`, `finalLin`
  (`bellInput_split`).
* `LCBackward`: `historyWith`, `finalWith`, `slotOp_add`, `slotOp_smul`.
* `LAppTestsLow`, `LAppRecord`: `final`, the prefix states `history P VA VB ψ t`,
  `history_apply_prefixEnv`, `final_apply_some`; registers through `TC.Regs.cfg`.

## Proof route

* `historyWith_add`, `historyWith_smul`: induction on `t` (`initVec` is linear;
  `Matrix.mulVec_add`, `Matrix.mulVec_smul`).
* `history_blank`, `history_filled`: induction on `t` generalizing `ω`, with `history_succ`,
  `history_succ_of_le`, `midOp_mulVec_apply`, `slotOp_mulVec_apply` and `Function.update_of_ne`
  (`t ≠ j`), `Function.update_self`; the base case is `initVec` (`TC.Env.blank`).
* `blankProj_mulVec_history`: `blankProj_mulVec_apply` and `history_blank`.
* `history_apply_prefixEnv`: induction on `t`.  For `t < P.L`: `history_succ`,
  `midOp_mulVec_apply`, `slotOp_mulVec_apply`, `prefixEnv_succ_self`, `update_prefixEnv_succ`,
  `TC.Protocol.prefixOp_succ`, `TC.Protocol.stepOp`, `Matrix.mul_apply`, `kronecker_apply`,
  `one_apply`, `Finset.sum_comm`.  For `t ≥ P.L`: `history_succ_of_le`,
  `TC.Protocol.prefixOp_succ_of_le` and `prefixEnv_of_le`.
* `final_apply_some`: `final_def`, `postOp_mulVec_apply`, `prefixEnv_of_le` (at `t = P.L`),
  `history_apply_prefixEnv`, `TC.Protocol.kraus_apply`, `TC.Protocol.pathOp`, `TC.krausOf_apply`,
  `Matrix.mul_apply`, `Finset.sum_comm`.  `final_apply_of_eq_none`: `postOp_mulVec_apply` and
  `history_filled` (`j < P.L`).
* `history_inner`: induction on `t`.  Base: `initVec`, sum over the blank environment, `pre_iso`
  entrywise.  Step: `Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`,
  `midOp_isometry`, `slotOp_adj_mul`, `Matrix.vecMul_one` and `blankProj_mulVec_history` (at
  `j = t`).
* `traceOutEnvJunk_final`: entrywise.  Split the sum over the environment `κ` into the filled
  environments `fun j => some (e j)` (injective in `e`; `final_apply_some`) and the environments
  with a blank register (`final_apply_of_eq_none`); then `TC.ofKraus_apply`,
  `Fintype.sum_prod_type`, `Finset.sum_comm`, `kronecker_apply`, `one_apply`, `vecMulVec_apply`,
  `Matrix.mul_apply`, `conjTranspose_apply`, `star_sum`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LC

noncomputable section

namespace LCPurifiedAux

/-- The squared Euclidean norm as an inner product. -/
theorem star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' (v x)

end LCPurifiedAux

section Runs

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

/-! ### Runs with arbitrary slot operators -/

/-- The run of the protocol with the slot operators `S j` (D5's history with `S_j` replaced by
`S j`): `v(0) = initVec ψ`, `v(t+1) = midOp t (S t v(t))` for `t < P.L`, constant for
`t ≥ P.L`. -/
def historyWith (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) :
    ℕ → Omega P R LA LB → ℂ
  | 0 => initVec P LA LB ψ
  | t + 1 =>
    if h : t < P.L then midOp P R LA LB ⟨t, h⟩ *ᵥ (S ⟨t, h⟩ *ᵥ historyWith S ψ t)
    else historyWith S ψ t

/-- The output of the run with the slot operators `S j`: `post ⊗ 1` after all slots. -/
def finalWith (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) :
    OmegaOut P R LA LB → ℂ :=
  postOp P R LA LB *ᵥ historyWith P S ψ P.L

@[simp] theorem historyWith_zero (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) :
    historyWith P S ψ 0 = initVec P LA LB ψ :=
  rfl

theorem historyWith_succ (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) {t : ℕ}
    (ht : t < P.L) :
    historyWith P S ψ (t + 1) = midOp P R LA LB ⟨t, ht⟩ *ᵥ (S ⟨t, ht⟩ *ᵥ historyWith P S ψ t) := by
  simp only [historyWith, dif_pos ht]

theorem historyWith_succ_of_le (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ)
    {t : ℕ} (ht : P.L ≤ t) : historyWith P S ψ (t + 1) = historyWith P S ψ t := by
  simp only [historyWith, dif_neg (not_lt.mpr ht)]

theorem historyWith_of_le (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) {t : ℕ}
    (ht : P.L ≤ t) : historyWith P S ψ t = historyWith P S ψ P.L := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [historyWith_succ_of_le P S ψ ht, ih]

/-- The history at time `t` depends only on the slot operators of the slots `j < t`. -/
theorem historyWith_congr {S S' : Fin P.L → CMatrix (Omega P R LA LB)} (ψ : In × R → ℂ) {t : ℕ}
    (h : ∀ j : Fin P.L, (j : ℕ) < t → S j = S' j) : historyWith P S ψ t = historyWith P S' ψ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    by_cases ht : t < P.L
    · rw [historyWith_succ P S ψ ht, historyWith_succ P S' ψ ht, h ⟨t, ht⟩ (Nat.lt_succ_self t),
        ih']
    · have ht' : P.L ≤ t := not_lt.mp ht
      rw [historyWith_succ_of_le P S ψ ht', historyWith_succ_of_le P S' ψ ht', ih']

theorem finalWith_def (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) :
    finalWith P S ψ = postOp P R LA LB *ᵥ historyWith P S ψ P.L :=
  rfl

theorem historyWith_add (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ φ : In × R → ℂ) (t : ℕ) :
    historyWith P S (ψ + φ) t = historyWith P S ψ t + historyWith P S φ t := by
  induction t with
  | zero =>
    funext ω
    simp only [historyWith_zero, initVec, Pi.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
    · simp
  | succ t ih =>
    by_cases ht : t < P.L
    · simp only [historyWith_succ P S _ ht, ih, Matrix.mulVec_add]
    · have ht' : P.L ≤ t := not_lt.mp ht
      simp only [historyWith_succ_of_le P S _ ht', ih]

theorem historyWith_smul (S : Fin P.L → CMatrix (Omega P R LA LB)) (c : ℂ) (ψ : In × R → ℂ)
    (t : ℕ) : historyWith P S (c • ψ) t = c • historyWith P S ψ t := by
  induction t with
  | zero =>
    funext ω
    simp only [historyWith_zero, initVec, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp
  | succ t ih =>
    by_cases ht : t < P.L
    · simp only [historyWith_succ P S _ ht, ih, Matrix.mulVec_smul]
    · have ht' : P.L ≤ t := not_lt.mp ht
      simp only [historyWith_succ_of_le P S _ ht', ih]

theorem finalWith_add (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ φ : In × R → ℂ) :
    finalWith P S (ψ + φ) = finalWith P S ψ + finalWith P S φ := by
  simp only [finalWith, historyWith_add, Matrix.mulVec_add]

theorem finalWith_smul (S : Fin P.L → CMatrix (Omega P R LA LB)) (c : ℂ) (ψ : In × R → ℂ) :
    finalWith P S (c • ψ) = c • finalWith P S ψ := by
  simp only [finalWith, historyWith_smul, Matrix.mulVec_smul]

/-- The output of the run with the slot operators `S j` is linear in the input. -/
def finalLin (S : Fin P.L → CMatrix (Omega P R LA LB)) :
    (In × R → ℂ) →ₗ[ℂ] (OmegaOut P R LA LB → ℂ) where
  toFun := finalWith P S
  map_add' := finalWith_add P S
  map_smul' := finalWith_smul P S

@[simp] theorem finalLin_apply (S : Fin P.L → CMatrix (Omega P R LA LB)) (ψ : In × R → ℂ) :
    finalLin P S ψ = finalWith P S ψ :=
  rfl

/-! ### The purified run -/

/-- **The history** `v(t)` of the purified run (LC D5): `v(0) = (pre ⊗ 1_R) ψ ⊗ |blank⟩` and
`v(t+1) = (mid_t ⊗ 1) S_t v(t)` for `t < P.L` (constant for `t ≥ P.L`), with the slot operators
`S_t = slotOp P R VA VB t` of the boxes with Stinespring isometries `VA`, `VB`. -/
def history (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) : ℕ → Omega P R LA LB → ℂ :=
  historyWith P (slotOp P R VA VB) ψ

/-- **The purified output** `v = (post ⊗ 1) v(P.L)` (LC D5) of the input `ψ ∈ ℂ^{In × R}`. -/
def final (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (ψ : In × R → ℂ) : OmegaOut P R LA LB → ℂ :=
  finalWith P (slotOp P R VA VB) ψ

variable (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

theorem history_def (ψ : In × R → ℂ) (t : ℕ) :
    history P VA VB ψ t = historyWith P (slotOp P R VA VB) ψ t :=
  rfl

@[simp] theorem history_zero (ψ : In × R → ℂ) : history P VA VB ψ 0 = initVec P LA LB ψ :=
  rfl

theorem history_succ (ψ : In × R → ℂ) {t : ℕ} (ht : t < P.L) :
    history P VA VB ψ (t + 1) =
      midOp P R LA LB ⟨t, ht⟩ *ᵥ (slotOp P R VA VB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) :=
  historyWith_succ P (slotOp P R VA VB) ψ ht

theorem history_succ_of_le (ψ : In × R → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    history P VA VB ψ (t + 1) = history P VA VB ψ t :=
  historyWith_succ_of_le P (slotOp P R VA VB) ψ ht

theorem history_of_le (ψ : In × R → ℂ) {t : ℕ} (ht : P.L ≤ t) :
    history P VA VB ψ t = history P VA VB ψ P.L :=
  historyWith_of_le P (slotOp P R VA VB) ψ ht

theorem final_def (ψ : In × R → ℂ) :
    final P VA VB ψ = postOp P R LA LB *ᵥ history P VA VB ψ P.L :=
  rfl

theorem final_eq_finalWith (ψ : In × R → ℂ) :
    final P VA VB ψ = finalWith P (slotOp P R VA VB) ψ :=
  rfl

/-! ### Supports -/

/-- **Blank registers** (LC D5): the registers `j ≥ t` of the history `v(t)` are blank. -/
theorem history_blank (ψ : In × R → ℂ) {t : ℕ} {j : Fin P.L} (hj : t ≤ (j : ℕ))
    {ω : Omega P R LA LB} (hω : ω.2.2 j ≠ none) : history P VA VB ψ t ω = 0 := by
  induction t generalizing ω with
  | zero =>
    simp only [history_zero, initVec]
    rw [if_neg]
    intro hblank
    exact hω (congrFun hblank j)
  | succ t ih =>
    by_cases ht : t < P.L
    · obtain ⟨x, r, κ⟩ := ω
      rw [history_succ P VA VB ψ ht, midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [slotOp_mulVec_apply]
      cases κ ⟨t, ht⟩ with
      | none => simp
      | some l =>
        simp only [Option.elim_some]
        have hne : j ≠ ⟨t, ht⟩ := by
          intro h
          have : (j : ℕ) = t := congrArg Fin.val h
          omega
        have hω' : (Function.update κ ⟨t, ht⟩ none) j ≠ none := by
          rw [Function.update_of_ne hne]
          exact hω
        have hsum : ∑ y', P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ l y.1 y' *
            history P VA VB ψ t ((y', y.2), r, Function.update κ ⟨t, ht⟩ none) = 0 :=
          Finset.sum_eq_zero fun y' _ => by
            rw [ih (Nat.le_of_succ_le hj) hω', mul_zero]
        rw [hsum, mul_zero]
    · rw [history_succ_of_le P VA VB ψ (not_lt.mp ht)]
      exact ih (Nat.le_of_succ_le hj) hω

/-- The registers `j < t` of the history `v(t)` are filled. -/
theorem history_filled (ψ : In × R → ℂ) {t : ℕ} {j : Fin P.L} (hj : (j : ℕ) < t)
    {ω : Omega P R LA LB} (hω : ω.2.2 j = none) : history P VA VB ψ t ω = 0 := by
  induction t generalizing ω with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ t ih =>
    by_cases ht : t < P.L
    · obtain ⟨x, r, κ⟩ := ω
      rw [history_succ P VA VB ψ ht, midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [slotOp_mulVec_apply]
      by_cases hjt : (j : ℕ) = t
      · have hj' : (⟨t, ht⟩ : Fin P.L) = j := Fin.ext hjt.symm
        rw [hj', show κ j = none from hω]
        simp
      · have hlt : (j : ℕ) < t := by omega
        have hne : j ≠ ⟨t, ht⟩ := fun h => hjt (congrArg Fin.val h)
        have hω' : (Function.update κ ⟨t, ht⟩ none) j = none := by
          rw [Function.update_of_ne hne]
          exact hω
        cases κ ⟨t, ht⟩ with
        | none => simp
        | some l =>
          simp only [Option.elim_some]
          have hsum : ∑ y', P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ l y.1 y' *
              history P VA VB ψ t ((y', y.2), r, Function.update κ ⟨t, ht⟩ none) = 0 :=
            Finset.sum_eq_zero fun y' _ => by
              rw [ih hlt hω', mul_zero]
          rw [hsum, mul_zero]
    · rw [history_succ_of_le P VA VB ψ (not_lt.mp ht)]
      exact ih (lt_of_lt_of_le j.isLt (not_lt.mp ht)) hω

theorem blankProj_mulVec_history (ψ : In × R → ℂ) {t : ℕ} {j : Fin P.L} (hj : t ≤ (j : ℕ)) :
    blankProj P R LA LB j *ᵥ history P VA VB ψ t = history P VA VB ψ t := by
  funext ω
  rw [blankProj_mulVec_apply]
  split_ifs with h
  · rfl
  · exact (history_blank P VA VB ψ hj h).symm

/-! ### Amplitudes -/

/-- **Path amplitudes of the history**: on the environment of the first `t` calls along `e`,
`v(t)` is the prefix operator of `e` applied to the input. -/
theorem history_apply_prefixEnv (ψ : In × R → ℂ) (e : Fin P.L → LA ⊕ LB) (t : ℕ)
    (x : Fin D × P.Mem) (r : R) :
    history P VA VB ψ t (x, r, prefixEnv e t) =
      ∑ i, (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre) x i * ψ (i, r) := by
  induction t generalizing x with
  | zero =>
    simp only [history_zero, prefixEnv_zero, initVec, ↓reduceIte,
      TC.Protocol.prefixOp_zero, Matrix.one_mul]
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [history_succ P VA VB ψ ht, midOp_mulVec_apply,
        P.prefixOp_succ (TC.krausOf VA) (TC.krausOf VB) e ht, Matrix.mul_assoc]
      have hstep : ∀ y : Fin D × P.Mem,
          (slotOp P R VA VB ⟨t, ht⟩ *ᵥ history P VA VB ψ t) (y, r, prefixEnv e (t + 1)) =
            ∑ i, ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) ⊗ₖ
                (1 : CMatrix P.Mem)) *
              (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre)) y i * ψ (i, r) := by
        intro ⟨y₁, y₂⟩
        rw [slotOp_mulVec_apply, prefixEnv_succ_self e ht, Option.elim_some,
          update_prefixEnv_succ e ht]
        simp_rw [ih]
        calc ∑ y₁' : Fin D, P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) y₁ y₁' *
              ∑ i : In, (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre) (y₁', y₂) i *
                ψ (i, r)
            = ∑ i : In, (∑ y₁' : Fin D,
                P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) y₁ y₁' *
                (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre) (y₁', y₂) i) *
                ψ (i, r) := by
              simp_rw [Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          _ = ∑ i : In, ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) ⊗ₖ
                (1 : CMatrix P.Mem)) *
              (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre)) (y₁, y₂) i * ψ (i, r) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
                Matrix.one_apply]
              refine Finset.sum_congr rfl fun y₁' _ => ?_
              rw [Finset.sum_eq_single y₂]
              · simp
              · intro y₂' _ hy₂'; simp [Ne.symm hy₂']
              · intro h; exact absurd (Finset.mem_univ y₂) h
      simp_rw [hstep]
      calc ∑ y : Fin D × P.Mem, P.mid ⟨t, ht⟩ x y *
            ∑ i : In, ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) ⊗ₖ
                (1 : CMatrix P.Mem)) *
              (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre)) y i * ψ (i, r)
          = ∑ i : In, (∑ y : Fin D × P.Mem, P.mid ⟨t, ht⟩ x y *
              ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) ⊗ₖ
                  (1 : CMatrix P.Mem)) *
                (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre)) y i) * ψ (i, r) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
        _ = ∑ i : In, (P.stepOp (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ (e ⟨t, ht⟩) *
              (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e t * P.pre)) x i * ψ (i, r) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [TC.Protocol.stepOp, Matrix.mul_assoc, Matrix.mul_apply]
    · have ht' : P.L ≤ t := not_lt.mp ht
      rw [history_succ_of_le P VA VB ψ ht',
        P.prefixOp_succ_of_le (TC.krausOf VA) (TC.krausOf VB) e ht',
        prefixEnv_of_le e (Nat.le_succ_of_le ht'), ← prefixEnv_of_le e ht']
      exact ih x

/-- **Path amplitudes of the output**: on the filled environment `e`, the purified output is
the Kraus operator `P.kraus … (e, z)` of the protocol applied to the input. -/
theorem final_apply_some (ψ : In × R → ℂ) (e : Fin P.L → LA ⊕ LB) (o : Out) (z : P.Junk)
    (r : R) :
    final P VA VB ψ ((o, z), r, fun j => some (e j)) =
      ∑ i, P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) := by
  rw [final_def, postOp_mulVec_apply, ← prefixEnv_of_le e le_rfl]
  simp_rw [history_apply_prefixEnv P VA VB ψ e P.L]
  calc ∑ y : Fin D × P.Mem, P.post (o, z) y *
        ∑ i : In, (P.prefixOp (TC.krausOf VA) (TC.krausOf VB) e P.L * P.pre) y i * ψ (i, r)
      = ∑ i : In, (∑ y : Fin D × P.Mem, TC.krausOf P.post z o y *
          (P.pathOp (TC.krausOf VA) (TC.krausOf VB) e * P.pre) y i) * ψ (i, r) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        rfl
    _ = ∑ i : In, P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TC.Protocol.kraus_apply, Matrix.mul_assoc, Matrix.mul_apply]

/-- The purified output vanishes on environments with a blank register. -/
theorem final_apply_of_eq_none (ψ : In × R → ℂ) {ω : OmegaOut P R LA LB} {j : Fin P.L}
    (hj : ω.2.2 j = none) : final P VA VB ψ ω = 0 := by
  obtain ⟨o, r, κ⟩ := ω
  rw [final_def, postOp_mulVec_apply]
  exact Finset.sum_eq_zero fun y _ => by
    rw [history_filled P VA VB ψ j.isLt hj, mul_zero]

/-! ### Isometry (H1) -/

/-- The history is an isometric image of the input (LC H1). -/
theorem history_inner (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ φ : In × R → ℂ) (t : ℕ) :
    star (history P VA VB ψ t) ⬝ᵥ history P VA VB φ t = star ψ ⬝ᵥ φ := by
  induction t with
  | zero =>
    simp only [history_zero, dotProduct, Pi.star_apply, initVec, Fintype.sum_prod_type]
    have hcollapse : ∀ (x : Fin D × P.Mem) (r : R),
        ∑ κ : TC.Env P.L (LA ⊕ LB),
          star (if κ = TC.Env.blank then ∑ i, P.pre x i * ψ (i, r) else 0) *
          (if κ = TC.Env.blank then ∑ i', P.pre x i' * φ (i', r) else 0) =
        star (∑ i, P.pre x i * ψ (i, r)) * (∑ i', P.pre x i' * φ (i', r)) := by
      intro x r
      rw [Finset.sum_eq_single TC.Env.blank]
      · simp
      · intro κ _ hκ; simp [hκ]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse]
    rw [← Fintype.sum_prod_type (f := fun x : Fin D × P.Mem =>
      ∑ r : R, star (∑ i : In, P.pre x i * ψ (i, r)) * ∑ i' : In, P.pre x i' * φ (i', r))]
    have hpre := P.pre_iso
    calc ∑ x : Fin D × P.Mem, ∑ r : R,
          star (∑ i : In, P.pre x i * ψ (i, r)) * (∑ i' : In, P.pre x i' * φ (i', r))
        = ∑ r : R, ∑ i : In, ∑ i' : In,
            star (ψ (i, r)) * (∑ x : Fin D × P.Mem, star (P.pre x i) * P.pre x i') * φ (i', r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hexp : ∀ x : Fin D × P.Mem,
              star (∑ i : In, P.pre x i * ψ (i, r)) * (∑ i' : In, P.pre x i' * φ (i', r)) =
              ∑ i : In, ∑ i' : In, star (ψ (i, r)) * (star (P.pre x i) * P.pre x i') * φ (i', r) := by
            intro x
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => by rw [star_mul']; ring
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ r : R, ∑ i : In, star (ψ (i, r)) * φ (i, r) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · have h1 := congrFun (congrFun hpre i) i
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
            rw [h1, mul_one]
          · intro i' _ hi'
            have h0 := congrFun (congrFun hpre i) i'
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply_ne (Ne.symm hi')] at h0
            rw [h0, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
      _ = ∑ i : In, ∑ r : R, star (ψ (i, r)) * φ (i, r) := Finset.sum_comm
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [history_succ P VA VB ψ ht, history_succ P VA VB φ ht, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, midOp_isometry, Matrix.vecMul_one,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        slotOp_adj_mul P VA VB hA hB ⟨t, ht⟩, ← Matrix.dotProduct_mulVec,
        blankProj_mulVec_history P VA VB φ le_rfl, ih]
    · rw [history_succ_of_le P VA VB ψ (not_lt.mp ht),
        history_succ_of_le P VA VB φ (not_lt.mp ht), ih]

theorem final_inner (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ φ : In × R → ℂ) :
    star (final P VA VB ψ) ⬝ᵥ final P VA VB φ = star ψ ⬝ᵥ φ := by
  rw [final_def, final_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    postOp_isometry, Matrix.vecMul_one, history_inner P VA VB hA hB]

/-- **H1**: the purified output has the norm of the input, `‖v‖ = ‖ψ‖`. -/
theorem final_norm (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) :
    ∑ ω, ‖final P VA VB ψ ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  have key := final_inner P VA VB hA hB ψ ψ
  rw [LCPurifiedAux.star_dotProduct_self, LCPurifiedAux.star_dotProduct_self] at key
  exact_mod_cast key

/-! ### Purification (H0) -/

/-- **Path expansion of the purified output**: tracing out the environment and the junk gives
the Kraus map of the protocol's Kraus operators, with the identity on the reference. -/
theorem traceOutEnvJunk_final (ψ : In × R → ℂ) :
    traceOutEnvJunk P (vecMulVec (final P VA VB ψ) (star (final P VA VB ψ))) =
      MatrixMap.ofKraus (fun p => P.kraus (TC.krausOf VA) (TC.krausOf VB) p ⊗ₖ (1 : CMatrix R))
        (vecMulVec ψ (star ψ)) := by
  ext ⟨o, r⟩ ⟨o', r'⟩
  rw [traceOutEnvJunk_apply, TC.ofKraus_apply]
  have hsum_filled : ∀ g : TC.Env P.L (LA ⊕ LB) → ℂ,
      (∀ κ, (∃ j : Fin P.L, κ j = none) → g κ = 0) →
      ∑ κ : TC.Env P.L (LA ⊕ LB), g κ =
        ∑ e : Fin P.L → LA ⊕ LB, g (fun j => some (e j)) := by
    intro g hg
    have hinj : Function.Injective (fun (e : Fin P.L → LA ⊕ LB) => fun j => some (e j)) := by
      intro e₁ e₂ h
      funext j
      exact Option.some.inj (congrFun h j)
    symm
    rw [← Finset.sum_image (f := g) fun a _ b _ h => hinj h]
    refine Finset.sum_subset (Finset.subset_univ _) fun κ _ hnot => ?_
    apply hg
    by_contra hall
    push Not at hall
    apply hnot
    have hex : ∀ j : Fin P.L, ∃ l : LA ⊕ LB, κ j = some l := fun j =>
      Option.ne_none_iff_exists'.mp (hall j)
    refine Finset.mem_image.mpr ⟨fun j => (hex j).choose, Finset.mem_univ _, ?_⟩
    funext j
    exact (hex j).choose_spec.symm
  have hLHS : ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB),
        vecMulVec (final P VA VB ψ) (star (final P VA VB ψ)) ((o, z), r, κ) ((o', z), r', κ) =
      ∑ e : Fin P.L → LA ⊕ LB, ∑ z : P.Junk, ∑ i : In, ∑ i' : In,
        P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) *
          (star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i') * star (ψ (i', r'))) := by
    have h1 : ∀ z : P.Junk,
        ∑ κ : TC.Env P.L (LA ⊕ LB),
          vecMulVec (final P VA VB ψ) (star (final P VA VB ψ)) ((o, z), r, κ) ((o', z), r', κ) =
        ∑ e : Fin P.L → LA ⊕ LB,
          final P VA VB ψ ((o, z), r, fun j => some (e j)) *
            star (final P VA VB ψ ((o', z), r', fun j => some (e j))) := by
      intro z
      rw [hsum_filled _ fun κ ⟨j, hj⟩ => by
        simp [Matrix.vecMulVec_apply, final_apply_of_eq_none P VA VB ψ (ω := ((o, z), r, κ)) hj]]
      rfl
    simp_rw [h1, final_apply_some]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => by rw [star_mul']
  rw [hLHS, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  have hterm : ((P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) ⊗ₖ (1 : CMatrix R)) *
        vecMulVec ψ (star ψ) *
        (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) ⊗ₖ (1 : CMatrix R))ᴴ)
        (o, r) (o', r') =
      ∑ i : In, ∑ i' : In,
        P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) *
          (star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i') * star (ψ (i', r'))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ (i' : In) (s' : R),
        (∑ i : In, ∑ s : R,
          P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * (if r = s then 1 else 0) *
            (ψ (i, s) * star (ψ (i', s')))) *
          star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i' *
            (if r' = s' then 1 else 0)) =
        if s' = r' then ∑ i : In,
          P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) *
            (star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i') * star (ψ (i', r')))
        else 0 := by
      intro i' s'
      by_cases hs' : s' = r'
      · subst hs'
        simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single r]
        · simp; ring
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ r) h
      · simp [hs', Ne.symm hs']
    have hsum_s' : ∀ i' : In,
        ∑ s' : R, (∑ i : In, ∑ s : R,
          P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * (if r = s then 1 else 0) *
            (ψ (i, s) * star (ψ (i', s')))) *
          star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i' *
            (if r' = s' then 1 else 0)) =
        ∑ i : In, P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o i * ψ (i, r) *
          (star (P.kraus (TC.krausOf VA) (TC.krausOf VB) (e, z) o' i') * star (ψ (i', r'))) := by
      intro i'
      rw [Finset.sum_eq_single r']
      · rw [hinner i' r', if_pos rfl]
      · intro s' _ hs'; rw [hinner i' s', if_neg hs']
      · intro h; exact absurd (Finset.mem_univ r') h
    simp_rw [hsum_s']
    exact Finset.sum_comm
  exact hterm.symm

/-- **H0, purification** (LC D5): `Tr_{env,Junk} |v⟩⟨v| = (P.channel A B ⊗ id_R)(|ψ⟩⟨ψ|)` for
the boxes `A = krausOf VA`, `B = krausOf VB`. -/
theorem purification (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) :
    traceOutEnvJunk P (vecMulVec (final P VA VB ψ) (star (final P VA VB ψ))) =
      ((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).map (vecMulVec ψ (star ψ)) := by
  rw [traceOutEnvJunk_final, P.channel_prod_id_kraus]

/-- **Expectations in the purified output** (LC C21 step 4): for `O` on the output and the
reference, `⟨v, (O ⊗ 1) v⟩ = Tr (O · (P.channel A B ⊗ id_R)(|ψ⟩⟨ψ|))`. -/
theorem expect_final (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (O : CMatrix (Out × R))
    (ψ : In × R → ℂ) :
    star (final P VA VB ψ) ⬝ᵥ (outRefOp P LA LB O *ᵥ final P VA VB ψ) =
      (O * ((P.channel (TC.krausOf VA) (TC.krausOf VB) (TC.krausOf_complete hA)
        (TC.krausOf_complete hB)).prod (Channel.idChannel R)).map
          (vecMulVec ψ (star ψ))).trace := by
  rw [expect_outRefOp, purification P VA VB hA hB]

end Runs

end

end Indefinite.LC
