import Indefinite.LCPurified
import Indefinite.LAppFreedman

/-!
# Records of proof devices on frozen environment registers (`LAppRecordA`)

The first part of `LAppRecord`, split at the boundary between the general record mechanism and
the sample of Definition D.4 (`LAppRecord` imports this file).  It formalizes decision (D-b) of
the appendix plan.  Every proof device (sample coins, design outcomes, survivor filters, binary
POVMs on a register, extra coins) is a measurement of one environment register, frozen after its
slot, applied right after that slot; its Kraus operators may depend on the records of the
earlier slots.  The joint law of all records is the finite probability `P(r) = ‖Π_r 𝒲 v‖²`, and
the probability of a prefix of records is the squared norm of the record-projected history at
that time ("cancel backwards").

**Paper.**  Appendix E (`sampling.tex`), `app:record`: "Write `𝒲` for the measurement
isometry"; the conditional state `eq:conditional` "holds conditional on earlier environment
measurements"; "The measurements are fixed, even though their outcome probabilities can depend
on the unknown gates".  `app:counts`: "Apply `C_i/2` as the success Kraus operator of a further
measurement in the proof. Keep the register on success. ... Neither outcome affects later
weights."

**Plan.**  Tier C outline Part 5.8 (row `LAppRecord`) and R11 (the purified model is
LC's: `LC.Omega`, `LC.slotOp`, `LC.historyWith`).  Source: lower-bound appendix outline (D-b)
("isometries `Env_i → Env_i ⊗ Rec_i` applied right after slot `i` ... The joint law of all records
is the finite probability `P(r) = ‖Π_r 𝒲 v‖²`, filtered by slots") and §5.4 entry `LAppRecord`
(`recordLaw`, `recordLaw_cond`: "condProb computed from the prefix state (cancel_backwards)").
This file takes over the roles of the source plan's `recordIso`, `recordIso_actsUpTo`
(`LAppPurified`) and `cancel_backwards` (`LAppCancel`) for record devices.

## Contents

* `envRegOp j M`: the operator `M` on the environment register `j` of `TC.Cfg X R L Lab`
  (identity elsewhere); its algebra (`envRegOp_mul`, `envRegOp_one`, `envRegOp_conjTranspose`,
  `envRegOp_add`, `envRegOp_smul`, `envRegOp_sum`, `envRegOp_commute`) and commutations
  (`kron_one_mul_envRegOp` with operators on the first factor, hence with `LC.midOp` and
  `LC.postOp`; `envRegOp_commute_midOp`; `envRegOp_commute_slotOp` for other slots).
* `regState j w`: the reduced state of register `j` of a vector `w` (`regState_posSemidef`,
  `trace_regState`), and `norm_envRegOp_mulVec : ‖(M on j) w‖² = Re Tr (M†M · regState j w)`,
  `norm_slotOp_mulVec_le` (`‖S_i w‖² ≤ ‖w‖²` for isometric boxes).
* `RecDevice L Lab Rec`: at every slot `j`, a complete family of Kraus operators on one register,
  indexed by the record `Rec j` and chosen from the earlier records (`adapted`).
* The record-projected runs: `devSlot` (slot `j`, then the device at `j`), `devHistory`,
  `devFinal`; `devHistory_congr` (the history at time `t` sees only the records `j < t`),
  `devHistory_blank`, `norm_devHistory_succ`.
* The law of the records: `devMass r = ‖devFinal r‖²`, `devMass_sum` (total mass `‖ψ‖²`),
  `devLaw : Records P.L Rec` (`Records.ofMass`), `devLaw_mass`, **cancel backwards**
  `devLaw_prefixMass` (prefix probabilities are squared norms of record-projected histories),
  `devLaw_prefixMass_succ` (the mass of the next outcome is `Re Tr (Kₓ†Kₓ ρ_i)` with the reduced
  state `ρ_i` of the register right after the slot) and `devLaw_cond` (the conditional law of
  the next record).
* The records as a measurement of the frozen registers at the end (the paper's `𝒲`):
  `devOut r` (the joint Kraus operator on `LC.OmegaOut`), `devOut_complete`, `devFinal_eq`.

## Conventions

* Configurations are `TC.Cfg X R L Lab = X × R × TC.Env L Lab`; during the run `X = Fin D × Mem`
  (`LC.Omega`), after `post` it is `Out × Junk` (`LC.OmegaOut`).  The label type of the purified
  model is `LA ⊕ LB`.
* Vectors are functions `Ω → ℂ`; squared norms are sums `∑ ω, ‖v ω‖ ^ 2` (as in `LCPurified`).
* Records are dependent functions `r : (j : Fin L) → Rec j`; the device at slot `j` uses
  `dev.kraus j r (r j)`, which depends on `r` only through the records `r i`, `i ≤ j`.
* The device of slot `j` acts after the slot operator `LC.slotOp` and before `LC.midOp`
  (`devSlot`); since it acts on register `j` only, this is the same as measuring the frozen
  register at the end (`devFinal_eq`).
* Time indices are `t : ℕ` (as `LC.historyWith` and `Records.prefixMass`).

## Deviations from the plans

* The plan's single `sampleIso`/`recordIso` is generalized to `RecDevice`, an adaptive family of
  register measurements (the survivor filter `C_i/2` of `app:counts` depends on the earlier
  sample); the sample of Def D.4 is the instance `sampleDevice` in `LAppRecord`.
* The plan's "isometry `Env_i → Env_i ⊗ Rec_i`" is represented by its Kraus family (the
  isometry is `TC.stine` of the lifted family, see `LAppRecord.sampleIso`); the law is
  `Records.ofMass` of the squared norms, with `hA`, `hB` (isometric boxes) and `hψ` (unit input)
  as arguments of `devLaw`.
* Added: `envRegOp`, `regState`, `norm_envRegOp_mulVec`, `devOut`, `devOut_complete`,
  `devFinal_eq`, `devHistory_congr`, `devHistory_blank`, `norm_devHistory_succ`.

## Use by later modules

* `LAppRecord`: everything (`sampleDevice`, `recordLaw := devLaw P (sampleDevice …)`,
  `regState` for the pair state of `eq:conditional`).
* `LAppCountsDir` ([H11]: survivor filter `C_i/2`, test of `|z⟩⟨z|`, joint test at one `A`
  call): its own `RecDevice` (the sample followed by the filter and the test on the same
  register), with `devLaw_prefixMass_succ`, `devLaw_cond`, `norm_devHistory_succ`,
  `norm_envRegOp_mulVec`.
* `LAppReserve`, `LAppGoodSamples`, `LAppSignedL`: `devLaw_prefixMass`, `devLaw_cond` with the
  Freedman inequalities of `LAppFreedman`.
* Tests on the record-projected output (the paper's `⟨𝒲 v| … |𝒲 v⟩`): `devFinal_eq`,
  `devOut_complete`.

## Proof route

* `envRegOp_mul`, `envRegOp_one`, `envRegOp_commute`: entrywise (`envRegOp_apply`,
  `Matrix.mul_apply`); the configurations that agree with `ω` off the register `j` are
  `(ω.1, ω.2.1, Function.update ω.2.2 j c)`, `c : Option Lab` (`Fintype.sum_equiv` or
  `Finset.sum_bij`), `Function.update_idem`, `Function.update_eq_self`, `Function.update_comm`.
* `kron_one_mul_envRegOp`: entrywise (`Matrix.mul_apply`, `kronecker_apply`, `one_apply`,
  `Fintype.sum_prod_type`, `Finset.sum_ite_eq`).  `envRegOp_commute_midOp` is its instance
  `A = P.mid j'` (`LC.midOp`).
* `envRegOp_commute_slotOp`: entrywise with `LC.slotOp_apply`; for `j ≠ j'` the condition
  `Function.update ω'.2.2 j' none = ω.2.2` fixes the register `j`, and
  `Function.update_comm`, `Function.update_of_ne`.
* `norm_slotOp_mulVec_le`: `LCPurifiedAux.star_dotProduct_self`, `Matrix.star_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`, `LC.slotOp_adj_mul` (`blankProj`),
  `LC.blankProj_mulVec_apply`.
* `regState_posSemidef`: `regState j w = ∑_ω [ω j blank] vecMulVec w_ω (star w_ω)` with
  `w_ω c = w (ω.1, ω.2.1, update ω.2.2 j c)`; `Matrix.posSemidef_vecMulVec_self_star`-type lemma
  and `Matrix.PosSemidef.sum`.  `trace_regState`: the map `(ω, c) ↦ (ω.1, ω.2.1, update ω.2.2 j c)`
  on `{ω | ω.2.2 j = none} × Option Lab` is a bijection onto all configurations.
* `norm_envRegOp_mulVec`: `(envRegOp j M *ᵥ w) (ω.1, ω.2.1, update ω.2.2 j c') =
  ∑_c M c' c * w_ω c` for `ω.2.2 j = none`; regroup the sum over configurations as in
  `trace_regState`; `Complex.sq_norm`, `Complex.normSq_eq_conj_mul_self`, `Matrix.trace`,
  `Matrix.mul_apply`, `Matrix.conjTranspose_apply`.
* `devHistory_blank`: induction on `t` (`LC.historyWith_succ`, `LC.midOp_mulVec_apply`,
  `envRegOp_apply`, `LC.slotOp_mulVec_apply`, `Function.update_of_ne`); the base case is
  `LC.initVec` (blank environment).
* `norm_devHistory_succ`: `LC.historyWith_succ`, `devSlot`, `Matrix.mulVec_mulVec`, and the
  unitary `LC.midOp` preserves sums of squares (`LC.midOp_isometry`, `Matrix.star_mulVec`,
  `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`, `LCPurifiedAux.star_dotProduct_self`).
* `devLaw_prefixMass_succ`: `devLaw_prefixMass` at `i + 1`, `norm_devHistory_succ`,
  `Function.update_self`, `dev.adapted` (`dev.kraus i (update r i x) = dev.kraus i r`),
  `devHistory_congr`, `norm_envRegOp_mulVec`.
* `devLaw_prefixMass`: for `t ≤ P.L`, `Records.prefixMass_eq_of_marginal` with
  `w t r = ∑ ω, ‖devHistory … r t ω‖²` (`hL`: `devLaw_mass`, `devMass`, `LC.finalWith_def` and
  `LC.postOp_isometry`; `hstep i r`: `norm_devHistory_succ`, `devHistory_congr`, `dev.adapted`,
  `norm_envRegOp_mulVec`, `dev.complete`, `trace_regState`, `LC.slotOp_adj_mul`,
  `devHistory_blank`); for `t ≥ P.L`, `Records.prefixMass_of_le` and `LC.historyWith_of_le`.
* `devMass_sum`: `Records`-free: the same backward marginalization from `t = P.L` down to `0`
  (sum over the records of the last slot first), ending with `LC.initVec` and `P.pre_iso`.
* `devOut_complete`: entrywise; `∑_{κ''} ∏_j a_j (κ'' j) = ∏_j ∑_c a_j c`
  (`Finset.prod_univ_sum`, `Fintype.piFinset_univ`), then sum over the records from the last
  slot down, using `dev.complete` and `dev.adapted` at each step (induction on the number of
  slots summed, as in `Records.prefixMass_eq_of_marginal`).
* `devFinal_eq`: move each `envRegOp j` past the later `LC.slotOp j'` (`envRegOp_commute_slotOp`),
  all `LC.midOp` (`envRegOp_commute_midOp`) and `LC.postOp` (`kron_one_mul_envRegOp`); the
  product of the `envRegOp j` over the distinct registers is `devOut r` (entrywise).
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Operators on one environment register -/

section EnvReg

variable {X R Lab : Type} {L : ℕ}

/-- The operator `M` on the environment register `j` of the configurations
`TC.Cfg X R L Lab = X × R × TC.Env L Lab`, the identity on everything else: the entry at
`(ω', ω)` is `M (ω'.2.2 j) (ω.2.2 j)` when `ω'` and `ω` agree off the register `j`, and `0`
otherwise.  (A blank register is the value `none`; `M` may act on it.) -/
def envRegOp [DecidableEq X] [DecidableEq R] [DecidableEq Lab] (j : Fin L)
    (M : CMatrix (Option Lab)) : CMatrix (TC.Cfg X R L Lab) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
      M (ω'.2.2 j) (ω.2.2 j)
    else 0

/-- **The reduced state of the environment register `j`** of a vector `w`:
`regState j w c c' = ∑ w (ω[j ↦ c]) · conj (w (ω[j ↦ c']))`, summed over the configurations `ω`
whose register `j` is blank (they enumerate the rest of the configuration). -/
def regState [Fintype X] [Fintype R] [Fintype Lab] [DecidableEq Lab] (j : Fin L)
    (w : TC.Cfg X R L Lab → ℂ) : CMatrix (Option Lab) :=
  Matrix.of fun c c' => ∑ ω : TC.Cfg X R L Lab,
    if ω.2.2 j = none then
      w (ω.1, ω.2.1, Function.update ω.2.2 j c) * star (w (ω.1, ω.2.1, Function.update ω.2.2 j c'))
    else 0

variable [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype Lab] [DecidableEq Lab]

private def cfgSplitEquiv (j : Fin L) :
    {ω : TC.Cfg X R L Lab // ω.2.2 j = none} × Option Lab ≃ TC.Cfg X R L Lab where
  toFun p := (p.1.1.1, p.1.1.2.1, Function.update p.1.1.2.2 j p.2)
  invFun ω :=
    (⟨(ω.1, ω.2.1, Function.update ω.2.2 j none), Function.update_self j none ω.2.2⟩, ω.2.2 j)
  left_inv p := by
    rcases p with ⟨⟨⟨x, r, κ⟩, hκ⟩, c⟩
    refine Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))) (by simp)
    funext i
    by_cases hi : i = j
    · subst hi; dsimp only at hκ; simp [hκ]
    · simp [Function.update_of_ne hi]
  right_inv ω := by
    rcases ω with ⟨x, r, κ⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]

omit [DecidableEq X] [DecidableEq R] [DecidableEq Lab] in
private theorem sum_cfg_eq_sum_blank_option {M : Type*} [AddCommMonoid M] (j : Fin L)
    (f : TC.Cfg X R L Lab → M) :
    ∑ ω : TC.Cfg X R L Lab, f ω =
      ∑ ω : TC.Cfg X R L Lab,
        if ω.2.2 j = none then ∑ c : Option Lab, f (ω.1, ω.2.1, Function.update ω.2.2 j c)
        else 0 := by
  rw [← (cfgSplitEquiv (X := X) (R := R) (Lab := Lab) j).sum_comp f, Fintype.sum_prod_type]
  rw [← Finset.sum_filter (p := fun ω : TC.Cfg X R L Lab => ω.2.2 j = none)]
  symm
  refine Finset.sum_bij (fun ω hω => ⟨ω, (Finset.mem_filter.mp hω).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
  · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro _ _; rfl

private theorem sum_cfg_update_eq {M : Type*} [AddCommMonoid M] (j : Fin L)
    (ω₀ : TC.Cfg X R L Lab) (f : TC.Cfg X R L Lab → M) :
    ∑ ω : TC.Cfg X R L Lab,
        (if ω.1 = ω₀.1 ∧ ω.2.1 = ω₀.2.1 ∧
            Function.update ω.2.2 j none = Function.update ω₀.2.2 j none then
          f ω
        else 0) =
      ∑ c : Option Lab, f (ω₀.1, ω₀.2.1, Function.update ω₀.2.2 j c) := by
  have hinj : Function.Injective (fun c : Option Lab => (ω₀.1, ω₀.2.1, Function.update ω₀.2.2 j c)) := by
    intro c₁ c₂ h
    have := congrFun (congrArg (fun p : TC.Cfg X R L Lab => p.2.2) h) j
    simpa using this
  symm
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hinj h)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨rfl, rfl, Function.update_idem _ _ _⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨ω.2.2 j, ?_⟩
    rcases ω with ⟨x, r, κ⟩
    simp only at h1 h2 h3 ⊢
    subst h1; subst h2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · dsimp only
      rw [Function.update_of_ne hi]
      have := congrFun h3 i
      simpa [Function.update_of_ne hi] using this.symm

omit [Fintype X] [Fintype R] [Fintype Lab] in
theorem envRegOp_apply (j : Fin L) (M : CMatrix (Option Lab)) (ω' ω : TC.Cfg X R L Lab) :
    envRegOp j M ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
        M (ω'.2.2 j) (ω.2.2 j)
      else 0 :=
  rfl

theorem envRegOp_mul (j : Fin L) (M N : CMatrix (Option Lab)) :
    envRegOp (X := X) (R := R) j (M * N) = envRegOp j M * envRegOp j N := by
  ext ω' ω
  rw [Matrix.mul_apply, envRegOp_apply]
  by_cases h : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h, Matrix.mul_apply]
    have hstep : ∀ ω'' : TC.Cfg X R L Lab,
        envRegOp j M ω' ω'' * envRegOp j N ω'' ω =
          if ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
              Function.update ω''.2.2 j none = Function.update ω.2.2 j none then
            M (ω'.2.2 j) (ω''.2.2 j) * N (ω''.2.2 j) (ω.2.2 j)
          else 0 := by
      intro ω''
      simp only [envRegOp_apply]
      by_cases h2 : ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          Function.update ω''.2.2 j none = Function.update ω.2.2 j none
      · have h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
            Function.update ω'.2.2 j none = Function.update ω''.2.2 j none :=
          ⟨h.1.trans h2.1.symm, h.2.1.trans h2.2.1.symm, h.2.2.trans h2.2.2.symm⟩
        rw [if_pos h1, if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, mul_zero]
    simp_rw [hstep]
    rw [sum_cfg_update_eq j ω (fun ω'' => M (ω'.2.2 j) (ω''.2.2 j) * N (ω''.2.2 j) (ω.2.2 j))]
    refine Finset.sum_congr rfl fun c _ => by simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun ω'' _ => ?_
    simp only [envRegOp_apply]
    by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
    · have h2 : ¬ (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          Function.update ω''.2.2 j none = Function.update ω.2.2 j none) := fun h2 =>
        h ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem envRegOp_one (j : Fin L) :
    envRegOp (X := X) (R := R) j (1 : CMatrix (Option Lab)) = 1 := by
  ext ω' ω
  simp only [envRegOp_apply, Matrix.one_apply]
  by_cases heq : ω' = ω
  · subst heq; simp
  · rw [if_neg heq]
    split_ifs with h1 h2
    · exfalso; apply heq
      rcases ω' with ⟨x', r', κ'⟩; rcases ω with ⟨x, r, κ⟩
      simp only at h1 h2
      refine Prod.ext h1.1 (Prod.ext h1.2.1 ?_)
      funext i
      by_cases hi : i = j
      · subst hi; exact h2
      · have := congrFun h1.2.2 i
        simpa [Function.update_of_ne hi] using this
    · rfl
    · rfl

omit [Fintype X] [Fintype R] [Fintype Lab] in
theorem envRegOp_conjTranspose (j : Fin L) (M : CMatrix (Option Lab)) :
    (envRegOp (X := X) (R := R) j M)ᴴ = envRegOp j Mᴴ := by
  ext ω' ω
  simp only [Matrix.conjTranspose_apply, envRegOp_apply]
  have hiff : (ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
      Function.update ω.2.2 j none = Function.update ω'.2.2 j none) ↔
      (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none) :=
    ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

omit [Fintype X] [Fintype R] [Fintype Lab] in
theorem envRegOp_add (j : Fin L) (M N : CMatrix (Option Lab)) :
    envRegOp (X := X) (R := R) j (M + N) = envRegOp j M + envRegOp j N := by
  ext ω' ω
  simp only [Matrix.add_apply, envRegOp_apply]
  split_ifs <;> simp

omit [Fintype X] [Fintype R] [Fintype Lab] in
theorem envRegOp_smul (j : Fin L) (c : ℂ) (M : CMatrix (Option Lab)) :
    envRegOp (X := X) (R := R) j (c • M) = c • envRegOp j M := by
  ext ω' ω
  simp only [Matrix.smul_apply, envRegOp_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype X] [Fintype R] [Fintype Lab] in
theorem envRegOp_sum {ι : Type*} (s : Finset ι) (j : Fin L) (M : ι → CMatrix (Option Lab)) :
    envRegOp (X := X) (R := R) j (∑ x ∈ s, M x) = ∑ x ∈ s, envRegOp j (M x) := by
  ext ω' ω
  simp only [Matrix.sum_apply, envRegOp_apply]
  split_ifs <;> simp

/-- Operators on distinct environment registers commute. -/
theorem envRegOp_commute {j j' : Fin L} (h : j ≠ j') (M N : CMatrix (Option Lab)) :
    Commute (envRegOp (X := X) (R := R) j M) (envRegOp (X := X) (R := R) j' N) := by
  show envRegOp (X := X) (R := R) j M * envRegOp j' N = envRegOp j' N * envRegOp j M
  have hhalf : ∀ (a b : Fin L) (_ : a ≠ b) (A B : CMatrix (Option Lab)) (ω' ω : TC.Cfg X R L Lab),
      (envRegOp (X := X) (R := R) a A * envRegOp (X := X) (R := R) b B) ω' ω =
        if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
            Function.update (Function.update ω'.2.2 a none) b none =
              Function.update (Function.update ω.2.2 a none) b none then
          A (ω'.2.2 a) (ω.2.2 a) * B (ω'.2.2 b) (ω.2.2 b)
        else 0 := by
    intro a b hab A B ω' ω
    rw [Matrix.mul_apply]
    by_cases hc : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
        Function.update (Function.update ω'.2.2 a none) b none =
          Function.update (Function.update ω.2.2 a none) b none
    · rw [if_pos hc]
      let ω₀ : TC.Cfg X R L Lab := (ω'.1, ω'.2.1, Function.update ω'.2.2 a (ω.2.2 a))
      rw [Finset.sum_eq_single ω₀]
      · have h1 : ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
            Function.update ω'.2.2 a none = Function.update ω₀.2.2 a none :=
          ⟨rfl, rfl, by simp [ω₀]⟩
        have h2 : ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧
            Function.update ω₀.2.2 b none = Function.update ω.2.2 b none := by
          refine ⟨hc.1, hc.2.1, ?_⟩
          funext i
          by_cases hib : i = b
          · subst hib; simp
          · by_cases hia : i = a
            · subst hia; simp [ω₀, Function.update_of_ne hab, Function.update_of_ne hib]
            · have := congrFun hc.2.2 i
              simpa [ω₀, Function.update_of_ne hia, Function.update_of_ne hib] using this
        simp only [envRegOp_apply]
        rw [if_pos h1, if_pos h2]
        simp only [ω₀, Function.update_self, Function.update_of_ne hab.symm]
      · intro ω'' _ hne
        simp only [envRegOp_apply]
        by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
            Function.update ω'.2.2 a none = Function.update ω''.2.2 a none
        · have h2 : ¬ (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
              Function.update ω''.2.2 b none = Function.update ω.2.2 b none) := by
            intro h2; apply hne
            rcases ω'' with ⟨x'', r'', κ''⟩
            simp only [ω₀] at h1 h2 ⊢
            refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm ?_)
            funext i
            by_cases hia : i = a
            · have := congrFun h2.2.2 a
              simp only [Function.update_of_ne hab] at this
              rw [hia]; simpa [ω₀] using this
            · have := congrFun h1.2.2 i
              simpa [Function.update_of_ne hia] using this.symm
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ ω₀) h0
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ω'' _ => ?_
      simp only [envRegOp_apply]
      by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
          Function.update ω'.2.2 a none = Function.update ω''.2.2 a none
      · have h2 : ¬ (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
            Function.update ω''.2.2 b none = Function.update ω.2.2 b none) := by
          intro h2; apply hc
          refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, ?_⟩
          have e1 := congrArg (fun κ => Function.update κ b none) h1.2.2
          have e2 := congrArg (fun κ => Function.update κ a none) h2.2.2
          dsimp only at e1 e2
          rw [Function.update_comm hab.symm none none ω''.2.2,
            Function.update_comm hab.symm none none ω.2.2] at e2
          exact e1.trans e2
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  ext ω' ω
  rw [hhalf j j' h M N ω' ω, hhalf j' j h.symm N M ω' ω]
  rw [Function.update_comm h.symm none none ω'.2.2, Function.update_comm h.symm none none ω.2.2]
  split_ifs <;> ring

/-- Operators on the first factor `X` (for example `mid ⊗ 1` and `post ⊗ 1`) commute with the
operators on an environment register. -/
theorem kron_one_mul_envRegOp {X' : Type} [Fintype X'] [DecidableEq X'] (A : Matrix X' X ℂ)
    (j : Fin L) (M : CMatrix (Option Lab)) :
    (A ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) * envRegOp (X := X) (R := R) j M =
      envRegOp (X := X') (R := R) j M * (A ⊗ₖ (1 : CMatrix (R × TC.Env L Lab))) := by
  ext ⟨x', r', κ'⟩ ⟨x, r, κ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Prod.mk.injEq, envRegOp_apply]
  trans (A x' x * if r' = r ∧ Function.update κ' j none = Function.update κ j none then
      M (κ' j) (κ j) else 0)
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single κ']
        · simp
        · intro κ'' _ hκ''; simp [Ne.symm hκ'']
        · intro h; exact absurd (Finset.mem_univ κ') h
      · intro r'' _ hr''; simp [Ne.symm hr'']
      · intro h; exact absurd (Finset.mem_univ r') h
    · intro x'' _ hx''
      exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by
        simp [hx'']
    · intro h; exact absurd (Finset.mem_univ x) h
  · symm
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single κ]
        · simp [mul_comm]
        · intro κ'' _ hκ''; simp [hκ'']
        · intro h; exact absurd (Finset.mem_univ κ) h
      · intro r'' _ hr''; simp [hr'']
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro x'' _ hx''
      exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => by
        simp [Ne.symm hx'']
    · intro h; exact absurd (Finset.mem_univ x') h

/-- The reduced state of a register is positive semidefinite (a sum of Gram matrices). -/
theorem regState_posSemidef (j : Fin L) (w : TC.Cfg X R L Lab → ℂ) :
    (regState j w).PosSemidef := by
  have heq : regState j w = ∑ ω : TC.Cfg X R L Lab,
      if ω.2.2 j = none then
        vecMulVec (fun c => w (ω.1, ω.2.1, Function.update ω.2.2 j c))
          (star fun c => w (ω.1, ω.2.1, Function.update ω.2.2 j c))
      else 0 := by
    ext c c'
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp [Matrix.vecMulVec_apply]
  rw [heq]
  refine Matrix.posSemidef_sum Finset.univ fun ω _ => ?_
  split_ifs
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · exact Matrix.PosSemidef.zero

/-- The trace of the reduced state of a register is the squared norm of the vector. -/
theorem trace_regState (j : Fin L) (w : TC.Cfg X R L Lab → ℂ) :
    (regState j w).trace = ((∑ ω, ‖w ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  simp only [Matrix.diag_apply, regState, Matrix.of_apply]
  rw [Finset.sum_comm]
  rw [sum_cfg_eq_sum_blank_option (X := X) (R := R) (Lab := Lab) j (fun ω => ((‖w ω‖ ^ 2 : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω.2.2 j = none
  · simp only [if_pos h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  · simp [h]

/-- **Squared norms after an operator on one register**:
`‖(M on j) w‖² = Re Tr (M†M · regState j w)`.  With a Kraus operator `M` this is the
probability (unnormalized) of its outcome. -/
theorem norm_envRegOp_mulVec (j : Fin L) (M : CMatrix (Option Lab)) (w : TC.Cfg X R L Lab → ℂ) :
    ∑ ω, ‖(envRegOp j M *ᵥ w) ω‖ ^ 2 = (Mᴴ * M * regState j w).trace.re := by
  have hact : ∀ (ω : TC.Cfg X R L Lab) (c' : Option Lab),
      (envRegOp j M *ᵥ w) (ω.1, ω.2.1, Function.update ω.2.2 j c') =
        ∑ c : Option Lab, M c' c * w (ω.1, ω.2.1, Function.update ω.2.2 j c) := by
    intro ω c'
    simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
    have hstep : ∀ ω'' : TC.Cfg X R L Lab,
        (if ω.1 = ω''.1 ∧ ω.2.1 = ω''.2.1 ∧
            Function.update (Function.update ω.2.2 j c') j none =
              Function.update ω''.2.2 j none then
          M (Function.update ω.2.2 j c' j) (ω''.2.2 j)
        else 0) * w ω'' =
        if ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
            Function.update ω''.2.2 j none = Function.update ω.2.2 j none then
          M c' (ω''.2.2 j) * w ω''
        else 0 := by
      intro ω''
      rw [Function.update_idem, Function.update_self]
      have hiff : (ω.1 = ω''.1 ∧ ω.2.1 = ω''.2.1 ∧
          Function.update ω.2.2 j none = Function.update ω''.2.2 j none) ↔
          (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          Function.update ω''.2.2 j none = Function.update ω.2.2 j none) :=
        ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
      by_cases h : ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          Function.update ω''.2.2 j none = Function.update ω.2.2 j none
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h, zero_mul]
    simp_rw [hstep]
    rw [sum_cfg_update_eq j ω (fun ω'' => M c' (ω''.2.2 j) * w ω'')]
    refine Finset.sum_congr rfl fun c _ => by simp
  have hC : ((∑ ω, ‖(envRegOp j M *ᵥ w) ω‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M * regState j w).trace := by
    rw [Complex.ofReal_sum, sum_cfg_eq_sum_blank_option (X := X) (R := R) (Lab := Lab) j]
    simp_rw [hact]
    have hLHS : ∑ ω : TC.Cfg X R L Lab,
          (if ω.2.2 j = none then
            ∑ c' : Option Lab,
              ((‖∑ c : Option Lab, M c' c * w (ω.1, ω.2.1, Function.update ω.2.2 j c)‖ ^ 2 : ℝ) : ℂ)
          else 0) =
        ∑ ω : TC.Cfg X R L Lab,
          if ω.2.2 j = none then
            ∑ c' : Option Lab, ∑ c₁ : Option Lab, ∑ c₂ : Option Lab,
              (star (M c' c₁) * M c' c₂) *
                (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                  star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
          else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by rw [star_mul']; ring
      · rfl
    rw [hLHS]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      regState, Matrix.of_apply]
    have hRHS : ∑ c₁ : Option Lab, ∑ c₂ : Option Lab,
          (∑ c' : Option Lab, star (M c' c₁) * M c' c₂) *
            ∑ ω : TC.Cfg X R L Lab,
              (if ω.2.2 j = none then
                w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                  star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁))
              else 0) =
        ∑ ω : TC.Cfg X R L Lab,
          if ω.2.2 j = none then
            ∑ c' : Option Lab, ∑ c₁ : Option Lab, ∑ c₂ : Option Lab,
              (star (M c' c₁) * M c' c₂) *
                (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                  star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
          else 0 := by
      calc ∑ c₁ : Option Lab, ∑ c₂ : Option Lab,
            (∑ c' : Option Lab, star (M c' c₁) * M c' c₂) *
              ∑ ω : TC.Cfg X R L Lab,
                (if ω.2.2 j = none then
                  w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                    star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁))
                else 0)
          = ∑ c₁ : Option Lab, ∑ c₂ : Option Lab, ∑ ω : TC.Cfg X R L Lab,
              if ω.2.2 j = none then
                ∑ c' : Option Lab, (star (M c' c₁) * M c' c₂) *
                  (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                    star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
              else 0 := by
            refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs
            · rw [Finset.sum_mul]
            · simp
        _ = ∑ ω : TC.Cfg X R L Lab, ∑ c₁ : Option Lab, ∑ c₂ : Option Lab,
              if ω.2.2 j = none then
                ∑ c' : Option Lab, (star (M c' c₁) * M c' c₂) *
                  (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                    star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
              else 0 := by
            trans ∑ c₁ : Option Lab, ∑ ω : TC.Cfg X R L Lab, ∑ c₂ : Option Lab,
              if ω.2.2 j = none then
                ∑ c' : Option Lab, (star (M c' c₁) * M c' c₂) *
                  (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                    star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
              else 0
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs
            · trans ∑ c₁ : Option Lab, ∑ c' : Option Lab, ∑ c₂ : Option Lab,
                (star (M c' c₁) * M c' c₂) *
                  (w (ω.1, ω.2.1, Function.update ω.2.2 j c₂) *
                    star (w (ω.1, ω.2.1, Function.update ω.2.2 j c₁)))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
            · simp
    rw [hRHS]
  have hre := congrArg Complex.re hC
  simpa only [Complex.ofReal_re] using hre

end EnvReg

/-! ### Record devices -/

/-- **A record device** (decision (D-b)): at every slot `j` a measurement of the environment
register `j` (frozen after the slot) with outcomes `Rec j`.  Its Kraus operators
`kraus j r x` may depend on the records `r i` of the earlier slots `i < j` (`adapted`), and they
form a complete family (`complete`).  Examples: the sample of Def D.4 (`sampleDevice` in
`LAppRecord`), survivor filters `C_i/2` and directional tests (`app:counts`), extra coins. -/
structure RecDevice (L : ℕ) (Lab : Type) [Fintype Lab] [DecidableEq Lab] (Rec : Fin L → Type)
    [∀ j, Fintype (Rec j)] where
  /-- The Kraus operator of the outcome `x` of the measurement at slot `j`, given the records
  `r` (only the records `r i`, `i < j`, matter: `adapted`). -/
  kraus : (j : Fin L) → ((i : Fin L) → Rec i) → Rec j → CMatrix (Option Lab)
  /-- The measurement at slot `j` is chosen from the records of the earlier slots. -/
  adapted : ∀ j, Records.DependsBefore j fun r => kraus j r
  /-- Each measurement is complete: `∑ₓ Kₓ† Kₓ = 1`. -/
  complete : ∀ j r, ∑ x, (kraus j r x)ᴴ * kraus j r x = 1
  /-- Every slot's outcome type is nonempty (otherwise `adapted` and `complete` would hold
  vacuously over the empty record space `(i : Fin L) → Rec i`). -/
  nonempty : ∀ j, Nonempty (Rec j)

/-! ### Record-projected runs and the law of the records -/

section Runs

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
  (dev : RecDevice P.L (LA ⊕ LB) Rec)
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

variable (R) in
/-- The device commutes with the memory unitary `mid j' ⊗ 1` of every slot. -/
theorem envRegOp_commute_midOp (j j' : Fin P.L) (M : CMatrix (Option (LA ⊕ LB))) :
    Commute (envRegOp (X := Fin D × P.Mem) (R := R) j M) (LC.midOp P R LA LB j') :=
  (kron_one_mul_envRegOp (P.mid j') j M).symm

variable (R) in
/-- An operator on the register `j` commutes with the slot operator of another slot `j'`. -/
theorem envRegOp_commute_slotOp {j j' : Fin P.L} (h : j ≠ j') (M : CMatrix (Option (LA ⊕ LB))) :
    Commute (envRegOp (X := Fin D × P.Mem) (R := R) j M) (LC.slotOp P R VA VB j') := by
  show envRegOp (X := Fin D × P.Mem) (R := R) j M * LC.slotOp P R VA VB j' =
    LC.slotOp P R VA VB j' * envRegOp (X := Fin D × P.Mem) (R := R) j M
  ext ω' ω
  have hL : (envRegOp (X := Fin D × P.Mem) (R := R) j M * LC.slotOp P R VA VB j') ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j' = none ∧
          Function.update (Function.update ω'.2.2 j' none) j none =
            Function.update ω.2.2 j none then
        M (ω'.2.2 j) (ω.2.2 j) *
          ((ω'.2.2 j').elim 0 fun l =>
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j' l ω'.1.1 ω.1.1)
      else 0 := by
    rw [Matrix.mul_apply]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j' = none ∧
        Function.update (Function.update ω'.2.2 j' none) j none =
          Function.update ω.2.2 j none
    · rw [if_pos hc]
      let ω₀ : LC.Omega P R LA LB := (ω'.1, ω'.2.1, Function.update ω'.2.2 j (ω.2.2 j))
      rw [Finset.sum_eq_single ω₀]
      · have h1 : ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
            Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none :=
          ⟨rfl, rfl, by simp [ω₀]⟩
        have h2 : ω₀.1.2 = ω.1.2 ∧ ω₀.2.1 = ω.2.1 ∧ Function.update ω₀.2.2 j' none = ω.2.2 := by
          refine ⟨hc.1, hc.2.1, ?_⟩
          funext i
          by_cases hij' : i = j'
          · subst hij'; simp [hc.2.2.1]
          · by_cases hij : i = j
            · subst hij; simp [ω₀, Function.update_of_ne h]
            · have := congrFun hc.2.2.2 i
              simpa [ω₀, Function.update_of_ne hij, Function.update_of_ne hij'] using this
        simp only [envRegOp_apply, LC.slotOp_apply]
        rw [if_pos h1, if_pos h2]
        simp only [ω₀, Function.update_self, Function.update_of_ne h.symm]
      · intro ω'' _ hne
        simp only [envRegOp_apply, LC.slotOp_apply]
        by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
            Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
        · have h2 : ¬ (ω''.1.2 = ω.1.2 ∧ ω''.2.1 = ω.2.1 ∧
              Function.update ω''.2.2 j' none = ω.2.2) := by
            intro h2; apply hne
            rcases ω'' with ⟨x'', r'', κ''⟩
            simp only [ω₀] at h1 h2 ⊢
            refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm ?_)
            funext i
            by_cases hij : i = j
            · have := congrFun h2.2.2 j
              simp only [Function.update_of_ne h] at this
              rw [hij]; simpa using this
            · have := congrFun h1.2.2 i
              simpa [Function.update_of_ne hij] using this.symm
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ ω₀) h0
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ω'' _ => ?_
      simp only [envRegOp_apply, LC.slotOp_apply]
      by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
      · have h2 : ¬ (ω''.1.2 = ω.1.2 ∧ ω''.2.1 = ω.2.1 ∧
            Function.update ω''.2.2 j' none = ω.2.2) := by
          intro h2; apply hc
          have hj' : ω.2.2 j' = none := by
            have := congrFun h2.2.2 j'
            simpa using this.symm
          refine ⟨(congrArg Prod.snd h1.1).trans h2.1, h1.2.1.trans h2.2.1, hj', ?_⟩
          have e1 := congrArg (fun κ => Function.update κ j' none) h1.2.2
          have e2 := congrArg (fun κ => Function.update κ j none) h2.2.2
          dsimp only at e1 e2
          rw [Function.update_comm h none none ω'.2.2,
            Function.update_comm h none none ω''.2.2] at e1
          exact e1.trans e2
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  have hR : (LC.slotOp P R VA VB j' * envRegOp (X := Fin D × P.Mem) (R := R) j M) ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j' = none ∧
          Function.update (Function.update ω'.2.2 j' none) j none =
            Function.update ω.2.2 j none then
        M (ω'.2.2 j) (ω.2.2 j) *
          ((ω'.2.2 j').elim 0 fun l =>
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j' l ω'.1.1 ω.1.1)
      else 0 := by
    rw [Matrix.mul_apply]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j' = none ∧
        Function.update (Function.update ω'.2.2 j' none) j none =
          Function.update ω.2.2 j none
    · rw [if_pos hc]
      let ω₀ : LC.Omega P R LA LB := (ω.1, ω.2.1, Function.update ω.2.2 j (ω'.2.2 j))
      rw [Finset.sum_eq_single ω₀]
      · have h2 : ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧
            Function.update ω₀.2.2 j none = Function.update ω.2.2 j none :=
          ⟨rfl, rfl, by simp [ω₀]⟩
        have h1 : ω'.1.2 = ω₀.1.2 ∧ ω'.2.1 = ω₀.2.1 ∧ Function.update ω'.2.2 j' none = ω₀.2.2 := by
          refine ⟨hc.1, hc.2.1, ?_⟩
          funext i
          by_cases hij' : i = j'
          · subst hij'; simp [ω₀, Function.update_of_ne h.symm, hc.2.2.1]
          · by_cases hij : i = j
            · subst hij; simp [ω₀, Function.update_of_ne h]
            · have := congrFun hc.2.2.2 i
              simpa [ω₀, Function.update_of_ne hij, Function.update_of_ne hij'] using this
        simp only [envRegOp_apply, LC.slotOp_apply]
        rw [if_pos h1, if_pos h2]
        simp only [ω₀, Function.update_self, mul_comm]
      · intro ω'' _ hne
        simp only [envRegOp_apply, LC.slotOp_apply]
        by_cases h2 : ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
            Function.update ω''.2.2 j none = Function.update ω.2.2 j none
        · have h1 : ¬ (ω'.1.2 = ω''.1.2 ∧ ω'.2.1 = ω''.2.1 ∧
              Function.update ω'.2.2 j' none = ω''.2.2) := by
            intro h1; apply hne
            rcases ω'' with ⟨x'', r'', κ''⟩
            simp only [ω₀] at h1 h2 ⊢
            refine Prod.ext h2.1 (Prod.ext h2.2.1 ?_)
            funext i
            by_cases hij : i = j
            · have := congrFun h1.2.2 j
              simp only [Function.update_of_ne h] at this
              rw [hij]; simpa using this.symm
            · have := congrFun h2.2.2 i
              simpa [Function.update_of_ne hij] using this
          rw [if_neg h1, zero_mul]
        · rw [if_neg h2, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ ω₀) h0
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ω'' _ => ?_
      simp only [envRegOp_apply, LC.slotOp_apply]
      by_cases h2 : ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          Function.update ω''.2.2 j none = Function.update ω.2.2 j none
      · have h1 : ¬ (ω'.1.2 = ω''.1.2 ∧ ω'.2.1 = ω''.2.1 ∧
            Function.update ω'.2.2 j' none = ω''.2.2) := by
          intro h1; apply hc
          have hj' : ω.2.2 j' = none := by
            have e1 := congrFun h1.2.2 j'
            have e2 := congrFun h2.2.2 j'
            simp only [Function.update_self, Function.update_of_ne h.symm] at e1 e2
            exact e2.symm.trans e1.symm
          refine ⟨h1.1.trans (congrArg Prod.snd h2.1), h1.2.1.trans h2.2.1, hj', ?_⟩
          have e1 := congrArg (fun κ => Function.update κ j none) h1.2.2
          exact e1.trans h2.2.2
        rw [if_neg h1, zero_mul]
      · rw [if_neg h2, mul_zero]
  rw [hL, hR]

/-- A slot operator of isometric boxes is a partial isometry (`S_iᴴ S_i = blankProj i`), so it
does not increase the squared Euclidean norm. -/
theorem norm_slotOp_mulVec_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (i : Fin P.L)
    (w : LC.Omega P R LA LB → ℂ) :
    ∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ w) ω‖ ^ 2 ≤ ∑ ω, ‖w ω‖ ^ 2 := by
  have hC : ((∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ w) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, if ω.2.2 i = none then ‖w ω‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [← LC.LCPurifiedAux.star_dotProduct_self, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, LC.slotOp_adj_mul P VA VB hA hB i, ← Matrix.dotProduct_mulVec]
    rw [Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, LC.blankProj_mulVec_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · simp
  have hre : ∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ w) ω‖ ^ 2 =
      ∑ ω, if ω.2.2 i = none then ‖w ω‖ ^ 2 else 0 := by
    exact_mod_cast hC
  rw [hre]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

variable (R) in
/-- The slot operator of slot `j` followed by the measurement of the device at slot `j`,
projected on the outcome `r j` (given the earlier records of `r`). -/
def devSlot (r : (j : Fin P.L) → Rec j) (j : Fin P.L) : CMatrix (LC.Omega P R LA LB) :=
  envRegOp (X := Fin D × P.Mem) (R := R) j (dev.kraus j r (r j)) * LC.slotOp P R VA VB j

/-- **The record-projected history** at time `t`: the run of the protocol with the device
measured right after every slot `j < t` and projected on the records `r j`.  Its squared norm is
the probability of the first `t` records (`devLaw_prefixMass`). -/
def devHistory (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) (t : ℕ) :
    LC.Omega P R LA LB → ℂ :=
  LC.historyWith P (devSlot P R dev VA VB r) ψ t

/-- The record-projected output `Π_r 𝒲 v` (the decoding `post` after all slots). -/
def devFinal (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) : LC.OmegaOut P R LA LB → ℂ :=
  LC.finalWith P (devSlot P R dev VA VB r) ψ

/-- The (unnormalized) probability `‖Π_r 𝒲 v‖²` of the record sequence `r`. -/
def devMass (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) : ℝ :=
  ∑ ω, ‖devFinal P dev VA VB ψ r ω‖ ^ 2

theorem devMass_nonneg (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    0 ≤ devMass P dev VA VB ψ r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The record-projected history at time `t` depends only on the records of the slots `j < t`. -/
theorem devHistory_congr (ψ : In × R → ℂ) {r r' : (j : Fin P.L) → Rec j} {t : ℕ}
    (h : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j) :
    devHistory P dev VA VB ψ r t = devHistory P dev VA VB ψ r' t := by
  refine LC.historyWith_congr P ψ fun j hj => ?_
  have hr : r j = r' j := h j hj
  have hkr : dev.kraus j r = dev.kraus j r' :=
    dev.adapted j r r' fun i hi => h i (lt_trans hi hj)
  simp only [devSlot, hr, hkr]

/-- The registers `j ≥ t` of the record-projected history at time `t` are blank. -/
theorem devHistory_blank (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) {t : ℕ} {j : Fin P.L}
    (hj : t ≤ (j : ℕ)) {ω : LC.Omega P R LA LB} (hω : ω.2.2 j ≠ none) :
    devHistory P dev VA VB ψ r t ω = 0 := by
  induction t generalizing ω with
  | zero =>
    simp only [devHistory, LC.historyWith_zero, LC.initVec]
    rw [if_neg]
    intro hblank
    exact hω (congrFun hblank j)
  | succ t ih =>
    by_cases ht : t < P.L
    · obtain ⟨x, y, κ⟩ := ω
      rw [devHistory, LC.historyWith_succ P _ ψ ht, LC.midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : j ≠ ⟨t, ht⟩ := by
        intro h
        have : (j : ℕ) = t := congrArg Fin.val h
        omega
      have hdev : (devSlot P R dev VA VB r ⟨t, ht⟩ *ᵥ devHistory P dev VA VB ψ r t) (z, y, κ) = 0 := by
        rw [devSlot, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
        refine Finset.sum_eq_zero fun ω' _ => ?_
        split_ifs with hcond
        · have hκ' : ω'.2.2 j ≠ none := by
            have := congrFun hcond.2.2 j
            simp only [Function.update_of_ne hne] at this
            rw [← this]
            exact hω
          rcases ω' with ⟨⟨d', m'⟩, r', κ'⟩
          change dev.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩) (κ ⟨t, ht⟩) (κ' ⟨t, ht⟩) *
            (LC.slotOp P R VA VB ⟨t, ht⟩ *ᵥ devHistory P dev VA VB ψ r t) ((d', m'), r', κ') = 0
          rw [LC.slotOp_mulVec_apply]
          cases hct : κ' ⟨t, ht⟩ with
          | none => simp
          | some l =>
            simp only [Option.elim_some]
            have hsum : ∑ d'' : Fin D,
                P.slotKraus (TC.krausOf VA) (TC.krausOf VB) ⟨t, ht⟩ l d' d'' *
                  devHistory P dev VA VB ψ r t ((d'', m'), r', Function.update κ' ⟨t, ht⟩ none) = 0 :=
              Finset.sum_eq_zero fun d'' _ => by
                have hupd : (Function.update κ' ⟨t, ht⟩ none) j ≠ none := by
                  rw [Function.update_of_ne hne]; exact hκ'
                rw [ih (Nat.le_of_succ_le hj) hupd, mul_zero]
            rw [hsum, mul_zero]
        · exact zero_mul _
      rw [← devHistory, hdev, mul_zero]
    · rw [devHistory, LC.historyWith_succ_of_le P _ ψ (not_lt.mp ht)]
      exact ih (Nat.le_of_succ_le hj) hω

/-- One step of the record-projected history, in norm (`mid` is unitary): the slot operator,
then the Kraus operator of the record `r i` on the register `i`. -/
theorem norm_devHistory_succ (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) (i : Fin P.L) :
    ∑ ω, ‖devHistory P dev VA VB ψ r ((i : ℕ) + 1) ω‖ ^ 2 =
      ∑ ω, ‖(envRegOp (X := Fin D × P.Mem) (R := R) i (dev.kraus i r (r i)) *ᵥ
        (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)) ω‖ ^ 2 := by
  have hC : ((∑ ω, ‖devHistory P dev VA VB ψ r ((i : ℕ) + 1) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, ‖(envRegOp (X := Fin D × P.Mem) (R := R) i (dev.kraus i r (r i)) *ᵥ
        (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)) ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LC.LCPurifiedAux.star_dotProduct_self, ← LC.LCPurifiedAux.star_dotProduct_self]
    rw [devHistory, LC.historyWith_succ P _ ψ i.isLt, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, LC.midOp_isometry, Matrix.vecMul_one,
      devSlot, ← Matrix.mulVec_mulVec]
    rfl
  exact_mod_cast hC

private theorem sum_norm_devHistory_succ (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (i : Fin P.L) (r : (j : Fin P.L) → Rec j) :
    ∑ x : Rec i,
        ∑ ω, ‖devHistory P dev VA VB ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2 =
      ∑ ω, ‖devHistory P dev VA VB ψ r i ω‖ ^ 2 := by
  have hterm : ∀ x : Rec i,
      ∑ ω, ‖devHistory P dev VA VB ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2 =
        ((dev.kraus i r x)ᴴ * dev.kraus i r x *
          regState (X := Fin D × P.Mem) (R := R) i
            (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re := by
    intro x
    rw [norm_devHistory_succ, Function.update_self]
    have hkr : dev.kraus i (Function.update r i x) = dev.kraus i r :=
      dev.adapted i _ _ fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) x r
    have hhis : devHistory P dev VA VB ψ (Function.update r i x) i =
        devHistory P dev VA VB ψ r i :=
      devHistory_congr P dev VA VB ψ fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) x r
    rw [hkr, hhis, norm_envRegOp_mulVec]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, dev.complete i r, Matrix.one_mul,
    trace_regState, Complex.ofReal_re]
  have hC : ((∑ ω, ‖(LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, ‖devHistory P dev VA VB ψ r i ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LC.LCPurifiedAux.star_dotProduct_self, ← LC.LCPurifiedAux.star_dotProduct_self,
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.slotOp_adj_mul P VA VB hA hB i, ← Matrix.dotProduct_mulVec]
    have hbp : LC.blankProj P R LA LB i *ᵥ devHistory P dev VA VB ψ r i =
        devHistory P dev VA VB ψ r i := by
      funext ω
      rw [LC.blankProj_mulVec_apply]
      split_ifs with h
      · rfl
      · exact (devHistory_blank P dev VA VB ψ r le_rfl h).symm
    rw [hbp]
  exact_mod_cast hC

/-- The record masses add up to the squared norm of the input (isometric boxes). -/
theorem devMass_sum (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) :
    ∑ r, devMass P dev VA VB ψ r = ∑ x, ‖ψ x‖ ^ 2 := by
  classical
  let r₀ : (j : Fin P.L) → Rec j := fun j => Classical.choice (dev.nonempty j)
  have hfin : ∀ r, devMass P dev VA VB ψ r =
      ∑ ω, ‖devHistory P dev VA VB ψ r P.L ω‖ ^ 2 := fun r => by
    have hC : ((devMass P dev VA VB ψ r : ℝ) : ℂ) =
        ((∑ ω, ‖devHistory P dev VA VB ψ r P.L ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [devMass, ← LC.LCPurifiedAux.star_dotProduct_self,
        ← LC.LCPurifiedAux.star_dotProduct_self,
        devFinal, LC.finalWith_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, LC.postOp_isometry, Matrix.vecMul_one]
      rfl
    exact_mod_cast hC
  have hback : ∀ t : ℕ, t ≤ P.L →
      ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
          ∀ j : Fin P.L, t ≤ (j : ℕ) → r j = r₀ j),
        ∑ ω, ‖devHistory P dev VA VB ψ r t ω‖ ^ 2 =
      ∑ ω, ‖devHistory P dev VA VB ψ r₀ 0 ω‖ ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hfilt : Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
          ∀ j : Fin P.L, 0 ≤ (j : ℕ) → r j = r₀ j) = {r₀} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun j => h j (Nat.zero_le _), fun h j _ => congrFun h j⟩
      rw [hfilt, Finset.sum_singleton]
    | succ t ih =>
      intro htL
      have ht : t < P.L := Nat.lt_of_succ_le htL
      let i : Fin P.L := ⟨t, ht⟩
      let Fs : Finset ((j : Fin P.L) → Rec j) :=
        Finset.univ.filter fun r => ∀ j : Fin P.L, t ≤ (j : ℕ) → r j = r₀ j
      let Fs1 : Finset ((j : Fin P.L) → Rec j) :=
        Finset.univ.filter fun r => ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → r j = r₀ j
      have hsplit :
          ∑ r ∈ Fs1, ∑ ω, ‖devHistory P dev VA VB ψ r (t + 1) ω‖ ^ 2 =
            ∑ r ∈ Fs, ∑ x : Rec i,
              ∑ ω, ‖devHistory P dev VA VB ψ (Function.update r i x) (t + 1) ω‖ ^ 2 := by
        conv_rhs => rw [← Finset.sum_product']
        refine Finset.sum_bij (fun r _ => (Function.update r i (r₀ i), r i)) ?_ ?_ ?_ ?_
        · intro r hr
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩,
            Finset.mem_univ _⟩
          dsimp only
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]
            have hne : (j : ℕ) ≠ t := fun e => hji (Fin.ext e)
            exact (Finset.mem_filter.mp hr).2 j (by omega)
        · intro r₁ _ r₂ _ h
          dsimp only at h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          funext j
          by_cases hji : j = i
          · subst hji; exact h2
          · have := congrFun h1 j
            simpa [Function.update_of_ne hji] using this
        · rintro ⟨r, x⟩ hp
          refine ⟨Function.update r i x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
          · have hji : j ≠ i := fun e => by have := congrArg Fin.val e; dsimp only [i] at this; omega
            rw [Function.update_of_ne hji]
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 j (by omega)
          · have hri : r i = r₀ i := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 i le_rfl
            dsimp only
            refine Prod.ext ?_ (by simp)
            funext j
            by_cases hji : j = i
            · subst hji; simp [hri]
            · simp [Function.update_of_ne hji]
        · intro r _
          dsimp only
          have hr : Function.update (Function.update r i (r₀ i)) i (r i) = r := by
            rw [Function.update_idem, Function.update_eq_self]
          rw [hr]
      change ∑ r ∈ Fs1, ∑ ω, ‖devHistory P dev VA VB ψ r (t + 1) ω‖ ^ 2 = _
      rw [hsplit]
      calc ∑ r ∈ Fs, ∑ x : Rec i,
              ∑ ω, ‖devHistory P dev VA VB ψ (Function.update r i x) (t + 1) ω‖ ^ 2
          = ∑ r ∈ Fs, ∑ ω, ‖devHistory P dev VA VB ψ r t ω‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ =>
              sum_norm_devHistory_succ P dev VA VB hA hB ψ i r
        _ = ∑ ω, ‖devHistory P dev VA VB ψ r₀ 0 ω‖ ^ 2 := ih (Nat.le_of_succ_le htL)
  simp_rw [hfin]
  have hfilt : Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
      ∀ j : Fin P.L, P.L ≤ (j : ℕ) → r j = r₀ j) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj; exact absurd j.isLt (not_lt.mpr hj)
  have h := hback P.L le_rfl
  rw [hfilt] at h
  rw [h]
  have hC : ((∑ ω, ‖devHistory P dev VA VB ψ r₀ 0 ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LC.LCPurifiedAux.star_dotProduct_self, ← LC.LCPurifiedAux.star_dotProduct_self]
    exact LC.history_inner P VA VB hA hB ψ ψ 0
  exact_mod_cast hC

/-- **The law of the records** of the device in the run of `P` with the boxes `VA`, `VB` on the
unit input `ψ`: `P(r) = ‖Π_r 𝒲 v‖²` (decision (D-b)). -/
def devLaw (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Records P.L Rec :=
  Records.ofMass (devMass P dev VA VB ψ) (devMass_nonneg P dev VA VB ψ)
    ((devMass_sum P dev VA VB hA hB ψ).trans hψ)

theorem devLaw_mass (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (r : (j : Fin P.L) → Rec j) :
    (devLaw P dev VA VB hA hB ψ hψ).mass r = devMass P dev VA VB ψ r :=
  Records.mass_ofMass _ _ _ r

/-- **Cancel backwards** (plan `recordLaw_cond`, source `cancel_backwards`): the probability that
the first `t` records agree with `r` is the squared norm of the record-projected history at time
`t`.  The later slots and devices are isometric on average and cancel. -/
theorem devLaw_prefixMass (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℕ) (r : (j : Fin P.L) → Rec j) :
    (devLaw P dev VA VB hA hB ψ hψ).prefixMass t r =
      ∑ ω, ‖devHistory P dev VA VB ψ r t ω‖ ^ 2 := by
  have hL : ∀ r' : (j : Fin P.L) → Rec j,
      ∑ ω, ‖devHistory P dev VA VB ψ r' P.L ω‖ ^ 2 = (devLaw P dev VA VB hA hB ψ hψ).mass r' := by
    intro r'
    rw [devLaw_mass, devMass]
    have hC : ((∑ ω, ‖devFinal P dev VA VB ψ r' ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ ω, ‖devHistory P dev VA VB ψ r' P.L ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [← LC.LCPurifiedAux.star_dotProduct_self, ← LC.LCPurifiedAux.star_dotProduct_self,
        devFinal, LC.finalWith_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, LC.postOp_isometry, Matrix.vecMul_one]
      rfl
    exact_mod_cast hC.symm
  by_cases ht : t ≤ P.L
  · exact (devLaw P dev VA VB hA hB ψ hψ).prefixMass_eq_of_marginal
      (fun s r' => ∑ ω, ‖devHistory P dev VA VB ψ r' s ω‖ ^ 2)
      hL (fun i r' => sum_norm_devHistory_succ P dev VA VB hA hB ψ i r') ht r
  · have hge : P.L ≤ t := le_of_not_ge ht
    rw [(devLaw P dev VA VB hA hB ψ hψ).prefixMass_of_le hge r,
      devHistory, LC.historyWith_of_le P _ ψ hge, ← devHistory]
    exact (hL r).symm

/-- **The probability of the next record**, unnormalized: given the earlier records of `r`, the
mass of the outcome `x` at slot `i` is `Re Tr (Kₓ† Kₓ ρ_i)`, where `ρ_i` is the reduced state of
the register `i` right after the slot (`regState`) and `Kₓ = dev.kraus i r x`. -/
theorem devLaw_prefixMass_succ (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : (j : Fin P.L) → Rec j) (x : Rec i) :
    (devLaw P dev VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) =
      ((dev.kraus i r x)ᴴ * dev.kraus i r x *
        regState (X := Fin D × P.Mem) (R := R) i
          (LC.slotOp P R VA VB i *ᵥ devHistory P dev VA VB ψ r i)).trace.re := by
  rw [devLaw_prefixMass, norm_devHistory_succ, Function.update_self]
  have hkr : dev.kraus i (Function.update r i x) = dev.kraus i r :=
    dev.adapted i _ _ fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) x r
  have hhis : devHistory P dev VA VB ψ (Function.update r i x) i =
      devHistory P dev VA VB ψ r i :=
    devHistory_congr P dev VA VB ψ fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) x r
  rw [hkr, hhis, norm_envRegOp_mulVec]

/-- **The conditional law of the next record** given the earlier ones: a ratio of squared norms
of record-projected histories. -/
theorem devLaw_cond (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (x : Rec i) (r : (j : Fin P.L) → Rec j) :
    (devLaw P dev VA VB hA hB ψ hψ).condProb i {r' | r' i = x} r =
      (∑ ω, ‖devHistory P dev VA VB ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2) /
        ∑ ω, ‖devHistory P dev VA VB ψ r i ω‖ ^ 2 := by
  rw [Records.condProb_next_eq, devLaw_prefixMass, devLaw_prefixMass]

variable (R) in
/-- The joint Kraus operator `Π_r` of all records `r` on the frozen environment registers of the
output (the paper's `𝒲`, projected on `r`): the product over the registers `j` of the Kraus
operators `dev.kraus j r (r j)`, the identity on the output, junk and reference. -/
def devOut (r : (j : Fin P.L) → Rec j) : CMatrix (LC.OmegaOut P R LA LB) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then ∏ j, dev.kraus j r (r j) (ω'.2.2 j) (ω.2.2 j) else 0

open Classical in
variable (R) in
/-- The joint record operators form a complete family (an adaptive sequence of complete
measurements). -/
theorem devOut_complete : ∑ r, (devOut P R dev r)ᴴ * devOut P R dev r = 1 := by
  have hsum_prod : ∀ (n t : ℕ), t + n = P.L → ∀ (r₀ : (j : Fin P.L) → Rec j)
      (κ₁ κ₂ : TC.Env P.L (LA ⊕ LB)),
      ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
          ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j),
        ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t ≤ (j : ℕ)),
          ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t ≤ (j : ℕ)),
        (1 : CMatrix (Option (LA ⊕ LB))) (κ₁ j) (κ₂ j) := by
    intro n
    induction n with
    | zero =>
      intro t htn r₀ κ₁ κ₂
      have htL : t = P.L := by omega
      subst htL
      have hfilt : (Finset.univ.filter fun r : (j : Fin P.L) → Rec j =>
          ∀ j : Fin P.L, (j : ℕ) < P.L → r j = r₀ j) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun j => h j j.isLt, fun h j _ => congrFun h j⟩
      have hemp : (Finset.univ.filter fun j : Fin P.L => P.L ≤ (j : ℕ)) = ∅ := by
        ext j; simp [not_le.mpr j.isLt]
      rw [hfilt, hemp, Finset.sum_singleton, Finset.prod_empty, Finset.prod_empty]
    | succ n ih =>
      intro t htn r₀ κ₁ κ₂
      have htL : t < P.L := by omega
      let i : Fin P.L := ⟨t, htL⟩
      have hprod_split : ∀ r : (j : Fin P.L) → Rec j,
          (∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t ≤ (j : ℕ)),
            ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j)) =
          ((dev.kraus i r (r i))ᴴ * dev.kraus i r (r i)) (κ₁ i) (κ₂ i) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t + 1 ≤ (j : ℕ)),
              ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j) := by
        intro r
        have hset : (Finset.univ.filter fun j : Fin P.L => t ≤ (j : ℕ)) =
            insert i (Finset.univ.filter fun j : Fin P.L => t + 1 ≤ (j : ℕ)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i]; omega
        rw [hset, Finset.prod_insert (by simp [i])]
      have hpart : ∀ f : ((j : Fin P.L) → Rec j) → ℂ,
          ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
              ∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j), f r =
            ∑ x : Rec i,
              ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
                  ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ i x j), f r := by
        intro f
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r
          simp only [Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro h
            refine ⟨r i, fun j hj => ?_⟩
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              have hne : (j : ℕ) ≠ t := fun e => hji (Fin.ext e)
              have hjlt : (j : ℕ) < t + 1 := hj
              exact h j (by omega)
          · rintro ⟨x, hx⟩ j hj
            have hji : j ≠ i := fun e => by have := congrArg Fin.val e; dsimp only [i] at this; omega
            have := hx j (Nat.lt_succ_of_lt hj)
            rwa [Function.update_of_ne hji] at this
        · intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro r hr₁ hr₂
          have h1 := (Finset.mem_filter.mp hr₁).2 i (Nat.lt_succ_self t)
          have h2 := (Finset.mem_filter.mp hr₂).2 i (Nat.lt_succ_self t)
          simp only [Function.update_self] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hpart]
      have hslice : ∀ x : Rec i,
          ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
              ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ i x j),
            ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t ≤ (j : ℕ)),
              ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j) =
          ((dev.kraus i r₀ x)ᴴ * dev.kraus i r₀ x) (κ₁ i) (κ₂ i) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t + 1 ≤ (j : ℕ)),
              (1 : CMatrix (Option (LA ⊕ LB))) (κ₁ j) (κ₂ j) := by
        intro x
        have heq : ∀ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
              ∀ j : Fin P.L, (j : ℕ) < t + 1 → r j = Function.update r₀ i x j),
            (∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t ≤ (j : ℕ)),
              ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j)) =
            ((dev.kraus i r₀ x)ᴴ * dev.kraus i r₀ x) (κ₁ i) (κ₂ i) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin P.L => t + 1 ≤ (j : ℕ)),
                ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (κ₁ j) (κ₂ j) := by
          intro r hr
          rw [hprod_split r]
          have hri : r i = x := by
            have := (Finset.mem_filter.mp hr).2 i (Nat.lt_succ_self t)
            simpa using this
          have hkr : dev.kraus i r = dev.kraus i r₀ :=
            dev.adapted i r r₀ fun j hj => by
              have hji : j ≠ i := ne_of_lt hj
              have := (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
              rwa [Function.update_of_ne hji] at this
          rw [hri, hkr]
        rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, ih (t + 1) (by omega) _ κ₁ κ₂]
      simp_rw [hslice]
      rw [← Finset.sum_mul]
      have hcomp := congrFun (congrFun (dev.complete i r₀) (κ₁ i)) (κ₂ i)
      rw [Matrix.sum_apply] at hcomp
      rw [hcomp]
      have hset : (Finset.univ.filter fun j : Fin P.L => t ≤ (j : ℕ)) =
          insert i (Finset.univ.filter fun j : Fin P.L => t + 1 ≤ (j : ℕ)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i]; omega
      rw [hset, Finset.prod_insert (by simp [i])]
  ext ω₁ ω₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ r : (j : Fin P.L) → Rec j,
      ((devOut P R dev r)ᴴ * devOut P R dev r) ω₁ ω₂ =
        if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then
          ∏ j : Fin P.L, ((dev.kraus j r (r j))ᴴ * dev.kraus j r (r j)) (ω₁.2.2 j) (ω₂.2.2 j)
        else 0 := by
    intro r
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
    · rw [if_pos h]
      rw [Finset.sum_eq_single ω₁.1]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ω₁.2.1]
        · simp only [Matrix.conjTranspose_apply, devOut, Matrix.of_apply, true_and, h.1, h.2,
            ↓reduceIte, star_prod, ← Finset.prod_mul_distrib]
          calc ∑ κ'' : Fin P.L → Option (LA ⊕ LB),
                ∏ j : Fin P.L,
                  star (dev.kraus j r (r j) (κ'' j) (ω₁.2.2 j)) *
                    dev.kraus j r (r j) (κ'' j) (ω₂.2.2 j)
              = ∏ j : Fin P.L, ∑ c : Option (LA ⊕ LB),
                  star (dev.kraus j r (r j) c (ω₁.2.2 j)) *
                    dev.kraus j r (r j) c (ω₂.2.2 j) :=
                (Fintype.prod_sum fun j c =>
                  star (dev.kraus j r (r j) c (ω₁.2.2 j)) *
                    dev.kraus j r (r j) c (ω₂.2.2 j)).symm
            _ = _ := Finset.prod_congr rfl fun j _ => by
                simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        · intro r'' _ hr''
          exact Finset.sum_eq_zero fun κ'' _ => by
            simp [Matrix.conjTranspose_apply, devOut, Matrix.of_apply, hr'']
        · intro h0; exact absurd (Finset.mem_univ ω₁.2.1) h0
      · intro x'' _ hx''
        exact Finset.sum_eq_zero fun p'' _ => by
          simp [Matrix.conjTranspose_apply, devOut, Matrix.of_apply, hx'']
      · intro h0; exact absurd (Finset.mem_univ ω₁.1) h0
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun x'' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ => ?_
      simp only [Matrix.conjTranspose_apply, devOut, Matrix.of_apply]
      by_cases h1 : x'' = ω₁.1 ∧ r'' = ω₁.2.1
      · have h2 : ¬ (x'' = ω₂.1 ∧ r'' = ω₂.2.1) := fun h2 =>
          h ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
        simp [h2]
      · simp [h1]
  simp_rw [hterm]
  by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
  · simp only [if_pos h]
    let r₀ : (j : Fin P.L) → Rec j := fun j => Classical.choice (dev.nonempty j)
    have hkey := hsum_prod P.L 0 (by omega) r₀ ω₁.2.2 ω₂.2.2
    have hfilt0 : (Finset.univ.filter fun r : (j : Fin P.L) → Rec j =>
        ∀ j : Fin P.L, (j : ℕ) < 0 → r j = r₀ j) = Finset.univ := by
      ext r
      exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
    have hfilt1 : (Finset.univ.filter fun j : Fin P.L => 0 ≤ (j : ℕ)) = Finset.univ := by
      ext j
      exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
    rw [hfilt0, hfilt1] at hkey
    rw [hkey]
    by_cases hκ : ω₁.2.2 = ω₂.2.2
    · have heq : ω₁ = ω₂ := Prod.ext h.1 (Prod.ext h.2 hκ)
      rw [if_pos heq]
      exact Finset.prod_eq_one fun j _ => by rw [hκ, Matrix.one_apply_eq]
    · have hne : ω₁ ≠ ω₂ := fun heq => hκ (congrArg (fun p => p.2.2) heq)
      rw [if_neg hne]
      have ⟨j, hj⟩ : ∃ j : Fin P.L, ω₁.2.2 j ≠ ω₂.2.2 j := by
        by_contra hall; push Not at hall; exact hκ (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · simp only [if_neg h, Finset.sum_const_zero]
    have hne : ω₁ ≠ ω₂ := fun heq => h ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq⟩
    rw [if_neg hne]

private def prodEnvRegOp {X : Type} [DecidableEq X] {L : ℕ} (s : Finset (Fin L))
    (f : Fin L → CMatrix (Option (LA ⊕ LB))) : CMatrix (TC.Cfg X R L (LA ⊕ LB)) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ j : Fin L, j ∉ s → ω'.2.2 j = ω.2.2 j then
      ∏ j ∈ s, f j (ω'.2.2 j) (ω.2.2 j)
    else 0

private theorem prodEnvRegOp_empty {X : Type} [DecidableEq X] {L : ℕ}
    (f : Fin L → CMatrix (Option (LA ⊕ LB))) :
    prodEnvRegOp (X := X) (R := R) ∅ f = 1 := by
  ext ω' ω
  simp only [prodEnvRegOp, Matrix.of_apply, Finset.notMem_empty, Finset.prod_empty,
    Matrix.one_apply]
  by_cases h : ω' = ω
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h1; apply h
    exact Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => h1.2.2 j not_false))

private theorem envRegOp_mul_prodEnvRegOp {X : Type} [Fintype X] [DecidableEq X] {L : ℕ}
    {s : Finset (Fin L)} {j : Fin L} (hj : j ∉ s) (f : Fin L → CMatrix (Option (LA ⊕ LB))) :
    envRegOp (X := X) (R := R) j (f j) * prodEnvRegOp (X := X) (R := R) s f =
      prodEnvRegOp (X := X) (R := R) (insert j s) f := by
  ext ω' ω
  rw [Matrix.mul_apply]
  change _ = prodEnvRegOp (X := X) (R := R) (insert j s) f ω' ω
  dsimp only [prodEnvRegOp]
  rw [Matrix.of_apply]
  by_cases hc : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      ∀ i : Fin L, i ∉ insert j s → ω'.2.2 i = ω.2.2 i
  · rw [if_pos hc, Finset.prod_insert hj]
    let ω₀ : TC.Cfg X R L (LA ⊕ LB) := (ω'.1, ω'.2.1, Function.update ω'.2.2 j (ω.2.2 j))
    rw [Finset.sum_eq_single ω₀]
    · have h1 : ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none :=
        ⟨rfl, rfl, by simp [ω₀]⟩
      have h2 : ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧
          ∀ i : Fin L, i ∉ s → ω₀.2.2 i = ω.2.2 i := by
        refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
        by_cases hij : i = j
        · subst hij; simp [ω₀]
        · simp only [ω₀, Function.update_of_ne hij]
          exact hc.2.2 i (by simp [hij, hi])
      simp only [envRegOp_apply, Matrix.of_apply]
      rw [if_pos h1, if_pos h2]
      simp only [ω₀, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [Function.update_of_ne hij]
    · intro ω'' _ hne
      simp only [envRegOp_apply, Matrix.of_apply]
      by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
          Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
      · have h2 : ¬ (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
            ∀ i : Fin L, i ∉ s → ω''.2.2 i = ω.2.2 i) := by
          intro h2; apply hne
          rcases ω'' with ⟨x'', r'', κ''⟩
          simp only [ω₀] at h1 h2 ⊢
          refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm ?_)
          funext i
          by_cases hij : i = j
          · rw [hij]; simpa using h2.2.2 j hj
          · have := congrFun h1.2.2 i
            simpa [Function.update_of_ne hij] using this.symm
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ ω₀) h0
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun ω'' _ => ?_
    simp only [envRegOp_apply, prodEnvRegOp, Matrix.of_apply]
    by_cases h1 : ω'.1 = ω''.1 ∧ ω'.2.1 = ω''.2.1 ∧
        Function.update ω'.2.2 j none = Function.update ω''.2.2 j none
    · have h2 : ¬ (ω''.1 = ω.1 ∧ ω''.2.1 = ω.2.1 ∧
          ∀ i : Fin L, i ∉ s → ω''.2.2 i = ω.2.2 i) := by
        intro h2; apply hc
        refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun i hi => ?_⟩
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        have := congrFun h1.2.2 i
        simp only [Function.update_of_ne hij] at this
        exact this.trans (h2.2.2 i his)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private theorem kron_one_mul_prodEnvRegOp {X X' : Type} [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] {L : ℕ} (A : Matrix X' X ℂ) (s : Finset (Fin L))
    (f : Fin L → CMatrix (Option (LA ⊕ LB))) :
    (A ⊗ₖ (1 : CMatrix (R × TC.Env L (LA ⊕ LB)))) * prodEnvRegOp (X := X) (R := R) s f =
      prodEnvRegOp (X := X') (R := R) s f * (A ⊗ₖ (1 : CMatrix (R × TC.Env L (LA ⊕ LB)))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prodEnvRegOp_empty, prodEnvRegOp_empty, Matrix.mul_one, Matrix.one_mul]
  | insert j s hj ih =>
    rw [← envRegOp_mul_prodEnvRegOp hj f, ← envRegOp_mul_prodEnvRegOp hj f, ← Matrix.mul_assoc,
      kron_one_mul_envRegOp, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem prodEnvRegOp_commute_slotOp {s : Finset (Fin P.L)} {j' : Fin P.L} (hj' : j' ∉ s)
    (f : Fin P.L → CMatrix (Option (LA ⊕ LB))) :
    Commute (prodEnvRegOp (X := Fin D × P.Mem) (R := R) s f) (LC.slotOp P R VA VB j') := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prodEnvRegOp_empty]
    show (1 : CMatrix (LC.Omega P R LA LB)) * LC.slotOp P R VA VB j' =
      LC.slotOp P R VA VB j' * (1 : CMatrix (LC.Omega P R LA LB))
    rw [Matrix.one_mul, Matrix.mul_one]
  | insert j s hj ih =>
    have hjj' : j ≠ j' := fun h => hj' (h ▸ Finset.mem_insert_self j s)
    have hjs : j' ∉ s := fun h => hj' (Finset.mem_insert_of_mem h)
    rw [← envRegOp_mul_prodEnvRegOp hj f]
    exact (envRegOp_commute_slotOp P R VA VB hjj' (f j)).mul_left (ih hjs)

private theorem prodEnvRegOp_univ_eq_devOut (r : (j : Fin P.L) → Rec j) :
    prodEnvRegOp (X := Out × P.Junk) (R := R) Finset.univ (fun j => dev.kraus j r (r j)) =
      devOut P R dev r := by
  ext ω' ω
  simp [prodEnvRegOp, devOut]

/-- **The records are a measurement of the frozen registers at the end** (decision (D-b)):
measuring the device right after every slot gives the same record-projected output as measuring
all registers of the purified output `v` (`LC.final`). -/
theorem devFinal_eq (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    devFinal P dev VA VB ψ r = devOut P R dev r *ᵥ LC.final P VA VB ψ := by
  have hhist : ∀ t : ℕ, t ≤ P.L →
      devHistory P dev VA VB ψ r t =
        prodEnvRegOp (X := Fin D × P.Mem) (R := R)
          (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t)
          (fun j => dev.kraus j r (r j)) *ᵥ LC.history P VA VB ψ t := by
    intro t ht
    induction t with
    | zero =>
      have hemp : (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < 0) = ∅ := by simp
      rw [hemp, prodEnvRegOp_empty, Matrix.one_mulVec]
      rfl
    | succ t ih =>
      have htL : t < P.L := Nat.lt_of_succ_le ht
      have hset : (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1) =
          insert ⟨t, htL⟩ (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨t, htL⟩ : Fin P.L) ∉
          Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t := by
        simp
      let Pt := prodEnvRegOp (X := Fin D × P.Mem) (R := R)
        (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t) (fun j => dev.kraus j r (r j))
      let Pt1 := prodEnvRegOp (X := Fin D × P.Mem) (R := R)
        (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1) (fun j => dev.kraus j r (r j))
      let E := envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, htL⟩ (dev.kraus ⟨t, htL⟩ r (r ⟨t, htL⟩))
      let S := LC.slotOp P R VA VB ⟨t, htL⟩
      let M := LC.midOp P R LA LB ⟨t, htL⟩
      have hEPt : E * Pt = Pt1 := by
        show E * Pt = prodEnvRegOp (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1) _
        rw [hset]
        exact envRegOp_mul_prodEnvRegOp hnot (fun j => dev.kraus j r (r j))
      have hSPt : S * Pt = Pt * S :=
        (prodEnvRegOp_commute_slotOp (R := R) P VA VB hnot (fun j => dev.kraus j r (r j))).eq.symm
      have hMPt1 : M * Pt1 = Pt1 * M :=
        kron_one_mul_prodEnvRegOp (R := R) (P.mid ⟨t, htL⟩)
          (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < t + 1)
          (fun j => dev.kraus j r (r j))
      have hmat : M * (E * (S * Pt)) = Pt1 * (M * S) := by
        calc M * (E * (S * Pt))
            = M * (E * (Pt * S)) := by rw [hSPt]
          _ = M * ((E * Pt) * S) := by rw [Matrix.mul_assoc E Pt S]
          _ = M * (Pt1 * S) := by rw [hEPt]
          _ = (M * Pt1) * S := by rw [Matrix.mul_assoc M Pt1 S]
          _ = (Pt1 * M) * S := by rw [hMPt1]
          _ = Pt1 * (M * S) := by rw [Matrix.mul_assoc Pt1 M S]
      change devHistory P dev VA VB ψ r (t + 1) = Pt1 *ᵥ LC.history P VA VB ψ (t + 1)
      rw [devHistory, LC.historyWith_succ P _ ψ htL, ← devHistory, ih (Nat.le_of_succ_le ht),
        devSlot, LC.history_succ P VA VB ψ htL]
      change M *ᵥ ((E * S) *ᵥ (Pt *ᵥ LC.history P VA VB ψ t)) =
        Pt1 *ᵥ (M *ᵥ (S *ᵥ LC.history P VA VB ψ t))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc M (E * S) Pt, Matrix.mul_assoc E S Pt, hmat, Matrix.mul_assoc Pt1 M S]
  rw [devFinal, LC.finalWith_def, ← devHistory, hhist P.L le_rfl]
  have huniv : (Finset.univ.filter fun j : Fin P.L => (j : ℕ) < P.L) = Finset.univ := by
    ext j; simp
  rw [huniv, Matrix.mulVec_mulVec, LC.postOp, kron_one_mul_prodEnvRegOp,
    prodEnvRegOp_univ_eq_devOut, ← Matrix.mulVec_mulVec, ← LC.postOp, ← LC.final_def]

end Runs

end

end Indefinite.LApp
