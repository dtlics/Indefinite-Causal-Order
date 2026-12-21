import Indefinite.LAppRecordA
import Indefinite.LAppDesign
import Indefinite.LCFamily2

/-!
# The sample of Definition D.4 and the conditional environment state (`LAppRecord`)

The sample that estimates the input frequencies (Appendix E, Definition D.4), as a record device
of `LAppRecordA` on the regime-2 purified model (labels `LC.Lab2 k` on both boxes); the law of
its records; the estimates `X_g`, the lists, the partial sums `S_i` and the weights
`C_i = (I + a S_i)⁻¹`; and the conditional state `eq:conditional` of the environment pair
`(u, v)` of an ordinary call ([H6]).

**Paper.**  Appendix E (`sampling.tex`), `app:record`.  At `τ = 0`, after tracing the returned
systems of an ordinary call, "its environment pair `(u,v)` has subnormalized state
`ρ ⊗ I/n + I/n ⊗ σ` (`eq:conditional`), independent of the new sign ... At `A`, `ρ` includes the
probability `1-p` of avoiding a mark.  At `B`, `σ` includes the rotation `G_h`.  This holds
conditional on earlier environment measurements."  Then: "At each ordinary call toss a fair
coin.  On heads, measure `u,v` separately using the Haar POVM `n|g⟩⟨g| dg` and store the estimate
`X_g = (n+1)|g⟩⟨g| - I` for each ... Keep separate `u` lists for `A,B`.  Use a common `v` list,
conjugating the estimates at `B` ... Let `S_i` sum the estimates strictly before `i` in a list.
Put `T_0 = m/n = bn`, `a = λ/T_0` and `C_i = (I+aS_i)^{-1}`, resetting to `I` if
`I+aS_i ⋡ I/2`."  The normalizations `eq:maps` built from `C_i` are `LAppCalibration`'s.

**Plan.**  Tier C outline Part 5.8 (row `LAppRecord`: deps `LCPurified`, `LAppDesign`,
`LCFamily2`, `LAppFreedman`), X10 (the finite 3-design), R29.  Source: lower-bound appendix outline
(D-a) (the Haar POVM is replaced by a finite weighted 3-design `Design`, FL35), (D-b) (records),
[H6] with its proof notes (1)–(4), [H8] (shadow moments, in `LAppDesign`), and §5.4 entry
`LAppRecord`: `sampleIso`, `recordLaw`, `Si`, `Ci`, `conditional_env_state`, `recordLaw_cond`.

## Contents

* Labels: `ordPart` (side, sign and registers `(u, v)` of an ordinary label), `sideLab`
  (`A` labels are `Sum.inl`, `B` labels `Sum.inr`), `ordProj` (the projector onto the ordinary
  labels of a register).
* The sample on one register: `SampleRec des = Option (Fin K × Fin K)` (`none`: tails, or not an
  ordinary label; `some (ku, kv)`: heads with the design outcomes of `u` and `v`), the Kraus
  family `regKraus des` (`regKraus_some_conjTranspose_mul`, `regKraus_complete`, `regKraus_none`),
  the record device `sampleDevice L des`, and the plan's isometry `sampleIso`
  (`sampleIso_isometry`).
* Estimates: `estU`, `estV` (conjugated at `B`), the lists `SampleList` (`uA`, `uB`, common `v`),
  `est`, `Si` (the sum of the estimates of a list strictly before time `t`), `Ci` (with the
  reset), `Cu`, `Cv` (the weights `C_i^u`, `C_i^v` of slot `i`); Hermiticity, traces
  (`trace_estU`, `trace_estV`, `trace_Si`: the number of estimates), `Si_succ`, `Si_update`,
  and predictability (`Si_dependsBefore`, `Ci_dependsBefore`, `Cu_dependsBefore`,
  `Cv_dependsBefore`).
* The pair state: `pairState P i f w` (the reduced state of `(u_i, v_i)` on the ordinary labels
  of sign `f` of register `i`, from `regState`), `envPairState` (summed over the sign),
  `pathState P S x G w` (the data state of `w` on path `x`, summed over the qubit, with the gate
  `G h` applied on qubit `h`).
* **[H6]** `pairState_A`, `pairState_B` (per sign) and `conditional_env_state_A`,
  `conditional_env_state_B` (summed): at `τ = 0`, for every vector `w` blank at register `i`
  (in particular every record-projected history, `recHistory_blank`).
* The law of the sample: `recHistory`, `recFinal`, `recordLaw` (instances of `devHistory`,
  `devFinal`, `devLaw`), `recordLaw_prefixMass`, `recordLaw_cond`; the outcome masses
  `recordLaw_prefixMass_some`, the marginals `recordLaw_sum_u`, `recordLaw_sum_v`, and the
  conditional means of the estimates `recordLaw_mean_estU`, `recordLaw_mean_estV` ([H8](2) with
  the fair coin).

## Conventions

* `n = 2^k = card (TC.Dat k)`; the design `des : Design (TC.Dat k)` has POVM elements
  `des.povm k = n wₖ |gₖ⟩⟨gₖ|` and Lüders Kraus operators `des.kraus k`; the estimate of the
  outcome `k` is `shadow (des.g k) = (n+1)|gₖ⟩⟨gₖ| - I`.
* Records are `r : SampleSeq L des = Fin L → SampleRec des`; slot `i` is in the `u` list
  `uList (pat i)` (`uA` at `A`, `uB` at `B`) and in the common `v` list.  Times are `t : ℕ`:
  `Si … t r` sums the estimates of the slots `j < t`, so `S_i` is `Si … i r` and `Si … P.L r`
  is the whole list.
* Pair states are matrices on `TC.Dat k × TC.Dat k` with `u` first and `v` second (so
  `QIT.partialTraceB` gives the state of `u`, `QIT.partialTraceA` that of `v`); entries are
  `w(a) · conj (w(b))` (`regState`).
* Masses are unnormalized: conditional expectations given the past `r` are the sums
  `∑ₓ prefixMass (i+1) (update r i x) · f x`, divided by `prefixMass i r`
  (`Records.condExp_eq_sum_update`).

## Deviations from the plans

* Split: the record mechanism (decision (D-b), "cancel backwards") is `LAppRecordA`; the plan's
  `recordLaw` is `devLaw` of the record device `sampleDevice` (an abbreviation here).
* The coin is tossed only at ordinary labels; its tails outcome and the non-ordinary labels share
  the record `none` (so the record does not reveal whether a call was ordinary).  The paper's
  indicator `o_i` of an unsampled ordinary call is the record `none` together with `ordProj` on
  register `i`; `regKraus_none` shows the weight `1/√2` (hence the weight two of unsampled
  positions).
* The sample is measured right after the slot (before `mid`); `devFinal_eq` identifies it with
  the paper's measurement `𝒲` of the frozen registers at the end.
* [H6] is stated per sign (`pairState_A`, `pairState_B`, factor `1/(2n)`) and summed over the
  sign (`conditional_env_state_A`, `conditional_env_state_B`, factor `1/n`), for an arbitrary
  vector `w` blank at register `i`: "conditional on earlier environment measurements" is the
  case `w = devHistory … r i` of any record device (`devHistory_blank`).  `ρ` and `σ` are
  `pathState … .zero` and `pathState … .one` (the data states on the paths, summed over the qubit;
  at `B` with `G_h` on qubit `h`); at `A` the factor `1-p` is explicit and needs `p ≤ 1`.
* `Si`, `Ci` take the pattern `pat : Fin L → Bool` (not the protocol), the list, a time `t : ℕ`
  and the records; the step `a` is a parameter (consumers use `TC.HighParams.a`).  The reset test
  `I/2 ⪯ I + a S` is decided classically.
* The conditional means and marginals ([H8] with the coin) are stated as identities of
  unnormalized masses (`recordLaw_mean_estU`, `recordLaw_mean_estV`, `recordLaw_sum_u`,
  `recordLaw_sum_v`); the plan's `condProb` form follows with `Records.condExp_eq_sum_update`.
* The clause "distinct paths or incoming bits give orthogonal output labels" of [H6] is the
  absence of cross terms inside the proofs of `pairState_A`, `pairState_B`; it is not stated
  separately.
* Added: `ordPart`, `sideLab`, `ordProj`, `regKraus`, `regKraus_some_conjTranspose_mul`,
  `regKraus_none`, `estU`, `estV`, `est`, `est_none`, `uList`, `inList`, `Cu`, `Cv`, `pairState`,
  `pathState`, `pairState_posSemidef`, `envPairState_posSemidef`, `pathState_posSemidef`,
  `trace_envPairState_le`, `recHistory_blank`, and the lemmas on `Si` and `Ci`.

## Use by later modules

* `LAppCalibration` ([H7]): `Cu`, `Cv`, `Ci`, `Ci_of_le`, `Ci_of_not_le`, `Ci_isHermitian`,
  `trace_Si`, `trace_estU`, `trace_estV` (at most `2m` estimates of trace one in a list).
* `LAppGoodSamples` ([H9]): `Si`, `Si_dependsBefore`, `recordLaw`, `recordLaw_prefixMass`,
  `recordLaw_mean_estU`, `recordLaw_mean_estV`, `recordLaw_sum_u`, `recordLaw_sum_v`,
  `envPairState_posSemidef`, `trace_envPairState_le`, `norm_slotOp_mulVec_le`, with
  `Design.shadow_mean_re`, `Design.shadow_second` and the Freedman inequalities.
* `LAppTelescoping` ([H10]): `Si_succ`, `Ci_of_le`, `est_uList`, `est_v`.
* `LAppCountsDir` ([H11]): `pairState_A`, `pairState_B`, `conditional_env_state_A`,
  `pathState_posSemidef`, `regKraus_none`, `regKraus_some_conjTranspose_mul`, `ordProj`,
  `recHistory_blank`, and `LAppRecordA`'s devices for the survivor filters and tests.
* `LAppReserve` ([H26]): `recordLaw`, `recordLaw_cond`, `Ci_dependsBefore`.
* `LAppSampleChange` ([H28]): `Si_update` (omit trial `t` with `est_none`), `regKraus`,
  `regKraus_some_conjTranspose_mul`, `recordLaw_sum_v`.

## Proof route

* `regKraus_some_conjTranspose_mul`: entrywise (`Matrix.mul_apply`, `Matrix.conjTranspose_apply`,
  `regKraus`); for `ordPart c₁ = some (s, f, u₁, v₁)` and `ordPart c₂ = some (s, f, u₂, v₂)` the
  sum over `c'` runs over `(u', v') ↦ some (sideLab s (.ord f u' v'))` (`ordPart_sideLab`), giving
  `(2 : ℂ)⁻¹ * ((des.kraus ku)ᴴ * des.kraus ku) u₁ u₂ * ((des.kraus kv)ᴴ * des.kraus kv) v₁ v₂`,
  then `Design.kraus_conjTranspose_mul`.  `regKraus_complete`: split the `Option` sum into `none`
  and `some (ku, kv)`, apply `regKraus_some_conjTranspose_mul` and `Design.povm_sum` twice.
* `pathState_posSemidef`: write the inner `Matrix.of` as a triple sum of `vecMulVec v (star v)`
  (`Matrix.posSemidef_vecMulVec_self_star`, `Matrix.posSemidef_sum`), then
  `Matrix.PosSemidef.mul_mul_conjTranspose_same`.
* `trace_envPairState_le`: `envPairState`'s trace is the sum of the diagonal entries of
  `regState i w` over the injective image `(f, u, v) ↦ some (sideLab (P.pattern i) (.ord f u v))`,
  each nonnegative (`Matrix.PosSemidef.diag_nonneg` on `regState_posSemidef`), hence bounded by
  `(regState i w).trace.re = ∑ ω, ‖w ω‖²` (`trace_regState`).
* `pairState_A`: `pairState`, `regState`, `LC.slotOp_mulVec_apply` at the configurations with
  register `i` filled by `Sum.inl (ord f u v)` (`Function.update_self`, `Function.update_idem`,
  and `hw` to drop the configurations with register `i` filled), `LC.boxA2_tau_zero`,
  `TC.krausOf_stine`, `LC.branchA2`, `LC.flipWire`, `TC.Sectors.coreOp_apply_lvl_lvl` and the
  other `coreOp` entry lemmas (`TC.Sectors.sum_eq`); the outward and return pieces land on
  different paths (no cross terms), `LC.gate2_mul_conjTranspose` removes the output rotations;
  `|amp2 k|² = 1/(2·2^k)` and `|√(1-p)|² = 1-p` (`hp`).  `pairState_B` likewise with
  `LC.krausOf_boxB2`, `LC.branchB2` (the input gate `G_h` stays).
* `conditional_env_state_A/B`: `Fin.sum_univ_two` and the per-sign identities.
* `recordLaw_prefixMass_some`: `devLaw_prefixMass_succ`, then
  `(regKraus (some (ku,kv)))ᴴ * regKraus (some (ku,kv))` is `1/2 · (Eᵤ ⊗ Eᵥ)` between ordinary
  labels of equal side and sign (`Design.kraus_conjTranspose_mul`); the slot output has labels
  of the side `P.pattern i` only (`LC.slotOp_apply`, `TC.Protocol.boxKraus`), so the trace
  against `regState` is the trace against `pairState` summed over the sign.
* `recordLaw_sum_u/v`: `recordLaw_prefixMass_some`, `Design.povm_sum`, and
  `Tr ((E ⊗ 1) Π) = Tr (E · Tr_B Π)`.  `recordLaw_mean_estU/V`: sum over `x` (`none` gives `0`),
  `recordLaw_sum_u/v`, `Design.trace_povm_mul`, the trace is real (`envPairState_posSemidef`,
  partial traces of PSD matrices), `Design.shadow_mean` resp. `Design.shadow_mean_conj`.
* `trace_estU/V`: `trace_shadow` with `des.g_unit` (resp. `des.conj.g_unit`).  `trace_Si`:
  `Matrix.trace_sum`, `Finset.sum_boole`-type counting.  `Si_succ`, `Si_update`:
  `Finset.filter` splits (`Finset.sum_filter`, `Finset.sum_update_of_mem`).
  `Ci_isHermitian`: `Matrix.IsHermitian.inv` of `1 + a S` (`Si_isHermitian`, `a` real).
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Ordinary labels -/

section Labels

variable {k : ℕ}

/-- The ordinary labels of a register of the regime-2 purified model: `some (b, f, u, v)` for
the label `ord f u v` of box `A` (`b = false`, `Sum.inl`) or box `B` (`b = true`, `Sum.inr`);
`none` for marks, `bot`, `unused` and the blank register. -/
def ordPart : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (Bool × Fin 2 × TC.Dat k × TC.Dat k)
  | some (Sum.inl (LC.Lab2.ord f u v)) => some (false, f, u, v)
  | some (Sum.inr (LC.Lab2.ord f u v)) => some (true, f, u, v)
  | _ => none

/-- The label `l` of box `A` (`false`: `Sum.inl l`) or box `B` (`true`: `Sum.inr l`), as written
by the slot operators (`TC.Protocol.boxKraus`). -/
def sideLab : Bool → LC.Lab2 k → LC.Lab2 k ⊕ LC.Lab2 k
  | false => Sum.inl
  | true => Sum.inr

theorem ordPart_sideLab (b : Bool) (f : Fin 2) (u v : TC.Dat k) :
    ordPart (some (sideLab b (.ord f u v))) = some (b, f, u, v) := by
  cases b <;> rfl

variable (k) in
/-- The projector onto the ordinary labels of a register. -/
def ordProj : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.diagonal fun c => if (ordPart c).isSome then 1 else 0

end Labels

/-! ### The sample measurement on one register (Def D.4) -/

section Sample

variable {k : ℕ}

/-- The record of the sample at one slot: `none` (tails, or not an ordinary call) or
`some (ku, kv)` (heads, with the design outcomes `ku` of `u` and `kv` of `v`). -/
abbrev SampleRec (des : Design (TC.Dat k)) : Type := Option (Fin des.K × Fin des.K)

/-- The record sequences of the sample in a run with `L` slots. -/
abbrev SampleSeq (L : ℕ) (des : Design (TC.Dat k)) : Type := Fin L → SampleRec des

/-- **The Kraus operators of the sample** on one environment register (Def D.4, decision (D-a)):
on an ordinary label, a fair coin; on heads the registers `u` and `v` are measured separately
with the Lüders operators `des.kraus` of the design POVM `n wₖ |gₖ⟩⟨gₖ|`.
* `regKraus des none` is diagonal: `1/√2` on the ordinary labels, `1` elsewhere.
* `regKraus des (some (ku, kv))` maps `ord f u v` to `ord f u' v'` (same box, same sign) with
  amplitude `(1/√2) · (Kₖᵤ)_{u'u} · (Kₖᵥ)_{v'v}`, and vanishes off the ordinary labels. -/
def regKraus (des : Design (TC.Dat k)) :
    SampleRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))
  | none => Matrix.diagonal fun c => if (ordPart c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1
  | some (ku, kv) => Matrix.of fun c' c =>
      match ordPart c', ordPart c with
      | some (s', f', u', v'), some (s, f, u, v) =>
          if s' = s ∧ f' = f then
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * des.kraus ku u' u * des.kraus kv v' v
          else 0
      | _, _ => 0

private theorem ordPart_eq_some_iff (c : Option (LC.Lab2 k ⊕ LC.Lab2 k))
    (s : Bool) (f : Fin 2) (u v : TC.Dat k) :
    ordPart c = some (s, f, u, v) ↔ c = some (sideLab s (.ord f u v)) := by
  cases c with
  | none => cases s <;> simp [ordPart, sideLab]
  | some l =>
    cases l with
    | inl l => cases l <;> cases s <;> simp [ordPart, sideLab]
    | inr l => cases l <;> cases s <;> simp [ordPart, sideLab]

private theorem star_inv_sqrt_two_mul_self :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The POVM element of a sampled outcome `(ku, kv)`: `½ (E_{ku} ⊗ E_{kv})` between ordinary
labels of equal side and sign, and `0` elsewhere. -/
theorem regKraus_some_conjTranspose_mul (des : Design (TC.Dat k)) (ku kv : Fin des.K)
    (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))) c₁ c₂ =
      match ordPart c₁, ordPart c₂ with
      | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
          if s₁ = s₂ ∧ f₁ = f₂ then
            (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂
          else 0
      | _, _ => 0 := by
  rw [Matrix.mul_apply]
  cases h1 : ordPart c₁ with
  | none =>
    refine Finset.sum_eq_zero fun c' _ => ?_
    simp [Matrix.conjTranspose_apply, regKraus, h1]
  | some p₁ =>
    rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
    cases h2 : ordPart c₂ with
    | none =>
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [Matrix.conjTranspose_apply, regKraus, h2]
    | some p₂ =>
      rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
      by_cases hsf : s₁ = s₂ ∧ f₁ = f₂
      · obtain ⟨rfl, rfl⟩ := hsf
        simp only [and_self, ↓reduceIte]
        have hinj : Function.Injective (fun p : TC.Dat k × TC.Dat k =>
            some (sideLab s₁ (.ord f₁ p.1 p.2))) := by
          intro p q hpq
          cases s₁ <;> simp only [sideLab, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
            LC.Lab2.ord.injEq, true_and] at hpq
          · exact Prod.ext hpq.1 hpq.2
          · exact Prod.ext hpq.1 hpq.2
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun p : TC.Dat k × TC.Dat k => some (sideLab s₁ (.ord f₁ p.1 p.2))))]
        · rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_prod_type]
          rw [show ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              (regKraus des (some (ku, kv)))ᴴ c₁ (some (sideLab s₁ (.ord f₁ u' v'))) *
                regKraus des (some (ku, kv)) (some (sideLab s₁ (.ord f₁ u' v'))) c₂ =
            ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
              (2 : ℂ)⁻¹ * (star (des.kraus ku u' u₁) * des.kraus ku u' u₂) *
                (star (des.kraus kv v' v₁) * des.kraus kv v' v₂) from by
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
            simp only [Matrix.conjTranspose_apply, regKraus, Matrix.of_apply,
              ordPart_sideLab, h1, h2, and_self, ↓reduceIte, star_mul']
            rw [← star_inv_sqrt_two_mul_self]; ring]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
          have hku := congrFun (congrFun (des.kraus_conjTranspose_mul ku) u₁) u₂
          have hkv := congrFun (congrFun (des.kraus_conjTranspose_mul kv) v₁) v₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hku hkv
          rw [← Finset.mul_sum, hku, hkv, mul_assoc]
        · intro c' _ hnot
          cases hc' : ordPart c' with
          | none => simp [Matrix.conjTranspose_apply, regKraus, hc', h1]
          | some p' =>
            rcases p' with ⟨s', f', u', v'⟩
            by_cases hsf' : s' = s₁ ∧ f' = f₁
            · obtain ⟨rfl, rfl⟩ := hsf'
              exfalso; apply hnot
              exact Finset.mem_image.mpr ⟨(u', v'), Finset.mem_univ _,
                ((ordPart_eq_some_iff c' s' f' u' v').mp hc').symm⟩
            · simp [Matrix.conjTranspose_apply, regKraus, hc', h1, hsf']
      · dsimp only
        rw [if_neg hsf]
        refine Finset.sum_eq_zero fun c' _ => ?_
        cases hc' : ordPart c' with
        | none => simp [Matrix.conjTranspose_apply, regKraus, hc', h1]
        | some p' =>
          rcases p' with ⟨s', f', u', v'⟩
          by_cases hsf' : s' = s₁ ∧ f' = f₁
          · obtain ⟨rfl, rfl⟩ := hsf'
            simp [Matrix.conjTranspose_apply, regKraus, hc', h2, hsf]
          · simp [Matrix.conjTranspose_apply, regKraus, hc', h1, hsf']

/-- The sample measurement is complete. -/
theorem regKraus_complete (des : Design (TC.Dat k)) :
    ∑ x, (regKraus des x)ᴴ * regKraus des x = 1 := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  ext c₁ c₂
  rw [Matrix.sum_apply, Fintype.sum_option, Fintype.sum_prod_type]
  have hnone : ((regKraus des none)ᴴ * regKraus des none) c₁ c₂ =
      if c₁ = c₂ then if (ordPart c₁).isSome then (2 : ℂ)⁻¹ else 1 else 0 := by
    simp only [regKraus, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases heq : c₁ = c₂
    · subst heq
      rw [if_pos rfl, if_pos rfl]
      by_cases hs : (ordPart c₁).isSome = true
      · simp only [Pi.star_apply, if_pos hs, star_inv_sqrt_two_mul_self]
      · simp only [Pi.star_apply, if_neg hs, star_one, mul_one]
    · rw [if_neg heq, if_neg heq]
  have hsome : ∑ ku : Fin des.K, ∑ kv : Fin des.K,
      ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))) c₁ c₂ =
      if c₁ = c₂ then if (ordPart c₁).isSome then (2 : ℂ)⁻¹ else 0 else 0 := by
    simp_rw [regKraus_some_conjTranspose_mul]
    cases h1 : ordPart c₁ with
    | none => simp
    | some p₁ =>
      rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
      cases h2 : ordPart c₂ with
      | none =>
        simp only [Finset.sum_const_zero]
        rw [if_neg]
        intro heq; subst heq; rw [h1] at h2; cases h2
      | some p₂ =>
        rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
        by_cases hsf : s₁ = s₂ ∧ f₁ = f₂
        · obtain ⟨rfl, rfl⟩ := hsf
          simp only [and_self, ↓reduceIte, Option.isSome_some]
          have hpu := congrFun (congrFun des.povm_sum u₁) u₂
          have hpv := congrFun (congrFun des.povm_sum v₁) v₂
          rw [Matrix.sum_apply, Matrix.one_apply] at hpu hpv
          simp_rw [← Finset.mul_sum]
          rw [hpv, ← Finset.sum_mul, ← Finset.mul_sum, hpu]
          have heq_iff : (c₁ = c₂) ↔ (u₁ = u₂ ∧ v₁ = v₂) := by
            rw [(ordPart_eq_some_iff c₁ s₁ f₁ u₁ v₁).mp h1,
              (ordPart_eq_some_iff c₂ s₁ f₁ u₂ v₂).mp h2]
            cases s₁ <;> simp [sideLab]
          by_cases huv : u₁ = u₂ ∧ v₁ = v₂
          · rw [if_pos (heq_iff.mpr huv), if_pos huv.1, if_pos huv.2, mul_one, mul_one]
          · rw [if_neg (mt heq_iff.mp huv)]
            by_cases hu : u₁ = u₂
            · have hv : v₁ ≠ v₂ := fun hv => huv ⟨hu, hv⟩
              rw [if_pos hu, if_neg hv, mul_zero]
            · rw [if_neg hu, mul_zero, zero_mul]
        · simp only [if_neg hsf, Finset.sum_const_zero]
          have hne : c₁ ≠ c₂ := fun heq => by
            subst heq; rw [h1] at h2; cases h2; exact hsf ⟨rfl, rfl⟩
          rw [if_neg hne]
  rw [hnone, hsome, Matrix.one_apply]
  split_ifs with heq hs
  · norm_num
  · simp
  · simp

/-- The tails outcome: weight `1/√2` on the ordinary labels, identity elsewhere. -/
theorem regKraus_none (des : Design (TC.Dat k)) :
    regKraus des none = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordProj k + (1 - ordProj k) := by
  ext c₁ c₂
  simp only [regKraus, ordProj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : c₁ = c₂
  · subst h
    simp only [if_true]
    split_ifs <;> ring
  · simp [h]

/-- **The sample as a record device**: the same (non-adaptive) measurement `regKraus des` at
every slot. -/
def sampleDevice (L : ℕ) (des : Design (TC.Dat k)) :
    RecDevice L (LC.Lab2 k ⊕ LC.Lab2 k) (fun _ => SampleRec des) where
  kraus _ _ x := regKraus des x
  adapted j := Records.dependsBefore_const j _
  complete _ _ := regKraus_complete des
  nonempty _ := ⟨none⟩

end Sample

/-! ### Estimates, lists and weights -/

/-- The three lists of estimates: the `u` list of box `A`, the `u` list of box `B`, and the
common `v` list. -/
inductive SampleList
  | uA
  | uB
  | v
  deriving DecidableEq, Fintype

/-- The `u` list of a slot of box `b` (`false`: `A`, `true`: `B`). -/
def uList (b : Bool) : SampleList := if b then .uB else .uA

/-- The slots of a list (for the pattern `pat` of the protocol). -/
def inList {L : ℕ} (pat : Fin L → Bool) : SampleList → Fin L → Bool
  | .uA, j => !pat j
  | .uB, j => pat j
  | .v, _ => true

section Estimates

variable {k : ℕ} (des : Design (TC.Dat k))

/-- The estimate `X_g = (n+1)|g⟩⟨g| - I` of the register `u` stored by the record (`0` on
tails). -/
def estU : SampleRec des → CMatrix (TC.Dat k)
  | none => 0
  | some (ku, _) => shadow (des.g ku)

/-- The estimate of the register `v` stored by the record, conjugated at `B` (`b = true`):
`X_{ḡ} = X_gᵀ` (`shadow_star`); `0` on tails. -/
def estV (b : Bool) : SampleRec des → CMatrix (TC.Dat k)
  | none => 0
  | some (_, kv) => if b then shadow (star (des.g kv)) else shadow (des.g kv)

/-- The estimate contributed by the record `x` of slot `j` to the list `ℓ` (`0` if the slot is
not in the list). -/
def est {L : ℕ} (pat : Fin L → Bool) : SampleList → Fin L → SampleRec des → CMatrix (TC.Dat k)
  | .uA, j, x => if pat j then 0 else estU des x
  | .uB, j, x => if pat j then estU des x else 0
  | .v, j, x => estV des (pat j) x

/-- **The partial sum `S`** of the list `ℓ` at time `t`: the estimates of the slots `j < t`
(strictly before `t`). -/
def Si {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (t : ℕ) (r : Fin L → SampleRec des) :
    CMatrix (TC.Dat k) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), est des pat ℓ j (r j)

open Classical in
/-- **The weight `C = (I + a S)⁻¹`** of the list `ℓ` at time `t`, reset to `I` if
`I + a S ⋡ I/2`. -/
def Ci {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des) : CMatrix (TC.Dat k) :=
  if (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r then
    (1 + (a : ℂ) • Si des pat ℓ t r)⁻¹
  else 1

/-- The weight `C_i^u` of slot `i` (its `u` list, before `i`). -/
def Cu {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (i : Fin L) (r : Fin L → SampleRec des) :
    CMatrix (TC.Dat k) :=
  Ci des pat a (uList (pat i)) i r

/-- The weight `C_i^v` of slot `i` (the common `v` list, before `i`). -/
def Cv {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (i : Fin L) (r : Fin L → SampleRec des) :
    CMatrix (TC.Dat k) :=
  Ci des pat a .v i r

theorem estU_isHermitian (x : SampleRec des) : (estU des x).IsHermitian := by
  cases x with
  | none => exact Matrix.isHermitian_zero
  | some p => exact shadow_isHermitian (des.g p.1)

theorem estV_isHermitian (b : Bool) (x : SampleRec des) : (estV des b x).IsHermitian := by
  cases x with
  | none => exact Matrix.isHermitian_zero
  | some p => cases b <;> exact shadow_isHermitian _

theorem est_isHermitian {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (j : Fin L)
    (x : SampleRec des) : (est des pat ℓ j x).IsHermitian := by
  cases ℓ with
  | uA =>
    by_cases h : pat j = true
    · rw [est, if_pos h]; exact Matrix.isHermitian_zero
    · rw [est, if_neg h]; exact estU_isHermitian des x
  | uB =>
    by_cases h : pat j = true
    · rw [est, if_pos h]; exact estU_isHermitian des x
    · rw [est, if_neg h]; exact Matrix.isHermitian_zero
  | v => exact estV_isHermitian des (pat j) x

/-- Each estimate has trace one (`Tr X_g = 1`). -/
theorem trace_estU (x : SampleRec des) : (estU des x).trace = if x.isSome then 1 else 0 := by
  cases x with
  | none => simp [estU]
  | some p => simp [estU, trace_shadow (des.g_unit p.1)]

theorem trace_estV (b : Bool) (x : SampleRec des) :
    (estV des b x).trace = if x.isSome then 1 else 0 := by
  cases x with
  | none => simp [estV]
  | some p =>
    cases b
    · simp [estV, trace_shadow (des.g_unit p.2)]
    · simpa [estV] using trace_shadow (des.conj.g_unit p.2)

@[simp] theorem est_none {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (j : Fin L) :
    est des pat ℓ j none = 0 := by
  cases ℓ <;> simp [est, estU, estV]

/-- At its own slot, the `u` list of the slot records the `u` estimate. -/
theorem est_uList {L : ℕ} (pat : Fin L → Bool) (i : Fin L) (x : SampleRec des) :
    est des pat (uList (pat i)) i x = estU des x := by
  cases h : pat i <;> simp [est, uList, h]

theorem est_v {L : ℕ} (pat : Fin L → Bool) (j : Fin L) (x : SampleRec des) :
    est des pat .v j x = estV des (pat j) x :=
  rfl

theorem Si_zero {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (r : Fin L → SampleRec des) :
    Si des pat ℓ 0 r = 0 := by
  simp [Si]

/-- The next partial sum adds the estimate of slot `t`. -/
theorem Si_succ {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des) :
    Si des pat ℓ (t + 1) r =
      Si des pat ℓ t r + if h : t < L then est des pat ℓ ⟨t, h⟩ (r ⟨t, h⟩) else 0 := by
  unfold Si
  by_cases h : t < L
  · rw [dif_pos h]
    have hset : (Finset.univ.filter fun j : Fin L => (j : ℕ) < t + 1) =
        insert ⟨t, h⟩ (Finset.univ.filter fun j : Fin L => (j : ℕ) < t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  · rw [dif_neg h, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := j.isLt; omega

/-- Changing the record of one slot `j` changes the partial sums after `j` by the difference of
the two estimates (for example, omitting the trial `j`: `x = none`). -/
theorem Si_update {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (t : ℕ) (j : Fin L)
    (x : SampleRec des) (r : Fin L → SampleRec des) :
    Si des pat ℓ t (Function.update r j x) =
      Si des pat ℓ t r + if (j : ℕ) < t then est des pat ℓ j x - est des pat ℓ j (r j) else 0 := by
  unfold Si
  by_cases hj : (j : ℕ) < t
  · rw [if_pos hj]
    have hmem : j ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < t) := by simp [hj]
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter fun i : Fin L => (i : ℕ) < t).erase j,
          est des pat ℓ i (Function.update r j x i) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin L => (i : ℕ) < t).erase j,
          est des pat ℓ i (r i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest]
    abel
  · rw [if_neg hj, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ j := fun h => hj (h ▸ (Finset.mem_filter.mp hi).2)
    rw [Function.update_of_ne hne]

theorem Si_isHermitian {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des) : (Si des pat ℓ t r).IsHermitian := by
  show (Si des pat ℓ t r)ᴴ = Si des pat ℓ t r
  rw [Si, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (est_isHermitian des pat ℓ j (r j)).eq

/-- The trace of a partial sum is the number of estimates in it (each of trace one). -/
theorem trace_Si {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des) :
    (Si des pat ℓ t r).trace =
      ((Finset.univ.filter fun j : Fin L =>
        (j : ℕ) < t ∧ inList pat ℓ j = true ∧ (r j).isSome = true).card : ℂ) := by
  rw [Si, Matrix.trace_sum]
  have htr : ∀ j : Fin L, (est des pat ℓ j (r j)).trace =
      if inList pat ℓ j = true ∧ (r j).isSome = true then 1 else 0 := by
    intro j
    cases ℓ with
    | uA =>
      cases h : pat j <;> simp [est, inList, h, trace_estU]
    | uB =>
      cases h : pat j <;> simp [est, inList, h, trace_estU]
    | v =>
      simp [est, inList, trace_estV]
  simp_rw [htr]
  rw [Finset.sum_boole, Finset.filter_filter]

/-- `S_i` is known before the record of slot `i` (predictable). -/
theorem Si_dependsBefore {L : ℕ} (pat : Fin L → Bool) (ℓ : SampleList) (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (Si des pat ℓ i) := by
  intro r r' h
  unfold Si
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_filter.mp hj).2]

/-- `C_i` is fixed before the coin of slot `i` (predictable). -/
theorem Ci_dependsBefore {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (Ci des pat a ℓ i) := by
  intro r r' h
  have hS : Si des pat ℓ i r = Si des pat ℓ i r' := Si_dependsBefore des pat ℓ i r r' h
  unfold Ci
  rw [hS]

theorem Cu_dependsBefore {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (Cu des pat a i) :=
  Ci_dependsBefore des pat a (uList (pat i)) i

theorem Cv_dependsBefore {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (i : Fin L) :
    Records.DependsBefore (Rec := fun _ : Fin L => SampleRec des) i (Cv des pat a i) :=
  Ci_dependsBefore des pat a .v i

theorem Ci_of_le {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des)
    (h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r) :
    Ci des pat a ℓ t r = (1 + (a : ℂ) • Si des pat ℓ t r)⁻¹ := by
  rw [Ci, if_pos h]

theorem Ci_of_not_le {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des)
    (h : ¬ (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • Si des pat ℓ t r) :
    Ci des pat a ℓ t r = 1 := by
  rw [Ci, if_neg h]

theorem Ci_isHermitian {L : ℕ} (pat : Fin L → Bool) (a : ℝ) (ℓ : SampleList) (t : ℕ)
    (r : Fin L → SampleRec des) : (Ci des pat a ℓ t r).IsHermitian := by
  classical
  unfold Ci
  split_ifs
  · exact (Matrix.isHermitian_one.add
      ((Si_isHermitian des pat ℓ t r).smul (show IsSelfAdjoint (a : ℂ) by simp [IsSelfAdjoint]))).inv
  · exact Matrix.isHermitian_one

end Estimates

/-! ### The sample isometry -/

section Iso

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))

/-- **The sample isometry** of slot `j` (plan `sampleIso`, decision (D-b)):
`Env_j → Env_j ⊗ Rec_j`, `ω ↦ ∑ₓ (regKraus des x on register j) ω ⊗ |x⟩` (record second). -/
def sampleIso (j : Fin P.L) :
    Matrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) × SampleRec des)
      (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) ℂ :=
  TC.stine fun x => envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des x)

theorem sampleIso_isometry (j : Fin P.L) : (sampleIso P R des j)ᴴ * sampleIso P R des j = 1 := by
  refine TC.stine_isometry ?_
  simp_rw [envRegOp_conjTranspose, ← envRegOp_mul, ← envRegOp_sum, regKraus_complete, envRegOp_one]

end Iso

/-! ### The pair state of an ordinary call ([H6]) -/

section PairState

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

/-- **The pair state of sign `f`** of the register `i` of `w`: the reduced state of the registers
`(u, v)` on the ordinary labels `ord f u v` of the box of slot `i` (`P.pattern i`), everything
else traced out (entries `w(a) · conj (w(b))`, `u` first). -/
def pairState (i : Fin P.L) (f : Fin 2) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun a b =>
    regState (X := Fin D × P.Mem) (R := R) i w (some (sideLab (P.pattern i) (.ord f a.1 a.2)))
      (some (sideLab (P.pattern i) (.ord f b.1 b.2)))

/-- **The environment pair state** of the register `i` of `w`: the pair state summed over the
sign (`envPairState s past` of the plan). -/
def envPairState (i : Fin P.L) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    CMatrix (TC.Dat k × TC.Dat k) :=
  ∑ f : Fin 2, pairState P i f w

/-- **The data state of `w` on the path `x`** (the paper's `ρ` for `x = 0`, `σ` for `x = 1`),
summed over the qubit `h`, with the gate `G h` applied on qubit `h`:
`∑_h G_h ρ_{x,h} G_h†`, `ρ_{x,h} d d' = ∑ w((lvl x h d, m), r, κ) · conj (w((lvl x h d', m), r, κ))`
(memory, reference and all environment registers traced out). -/
def pathState (S : TC.Sectors k D) (x : TC.Path) (G : Fin 2 → CMatrix (TC.Dat k))
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) : CMatrix (TC.Dat k) :=
  ∑ h : Fin 2, G h * (Matrix.of fun d d' : TC.Dat k => ∑ m : P.Mem, ∑ y : R,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        w ((S.lvl x h d, m), y, κ) * star (w ((S.lvl x h d', m), y, κ))) * (G h)ᴴ

theorem pairState_posSemidef (i : Fin P.L) (f : Fin 2)
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) : (pairState P i f w).PosSemidef :=
  (regState_posSemidef (X := Fin D × P.Mem) (R := R) i w).submatrix
    (fun a : TC.Dat k × TC.Dat k => some (sideLab (P.pattern i) (.ord f a.1 a.2)))

theorem envPairState_posSemidef (i : Fin P.L) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (envPairState P i w).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun f _ => pairState_posSemidef P i f w

theorem pathState_posSemidef (S : TC.Sectors k D) (x : TC.Path)
    (G : Fin 2 → CMatrix (TC.Dat k)) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (pathState P S x G w).PosSemidef := by
  unfold pathState
  refine Matrix.posSemidef_sum Finset.univ fun h _ => ?_
  have hinner : (Matrix.of fun d d' : TC.Dat k => ∑ m : P.Mem, ∑ y : R,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        w ((S.lvl x h d, m), y, κ) * star (w ((S.lvl x h d', m), y, κ))).PosSemidef := by
    have heq : (Matrix.of fun d d' : TC.Dat k => ∑ m : P.Mem, ∑ y : R,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          w ((S.lvl x h d, m), y, κ) * star (w ((S.lvl x h d', m), y, κ))) =
        ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          vecMulVec (fun d : TC.Dat k => w ((S.lvl x h d, m), y, κ))
            (star fun d : TC.Dat k => w ((S.lvl x h d, m), y, κ)) := by
      ext d d'
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    exact Matrix.posSemidef_sum Finset.univ fun m _ =>
      Matrix.posSemidef_sum Finset.univ fun y _ =>
      Matrix.posSemidef_sum Finset.univ fun κ _ =>
        Matrix.posSemidef_vecMulVec_self_star _
  exact hinner.mul_mul_conjTranspose_same (G h)

/-- The trace of the environment pair state is bounded by the squared norm of the vector
(the ordinary labels of the box form a subset of the register basis). -/
theorem trace_envPairState_le (i : Fin P.L) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    (envPairState P i w).trace.re ≤ ∑ ω, ‖w ω‖ ^ 2 := by
  let g : Fin 2 × (TC.Dat k × TC.Dat k) → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun p => some (sideLab (P.pattern i) (.ord p.1 p.2.1 p.2.2))
  have hinj : Function.Injective g := by
    intro p q hpq
    cases hp : P.pattern i <;> simp only [g, hp, sideLab, Option.some.injEq, Sum.inl.injEq,
      Sum.inr.injEq, LC.Lab2.ord.injEq] at hpq
    · exact Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2)
    · exact Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2)
  have htr : (envPairState P i w).trace.re =
      ∑ p : Fin 2 × (TC.Dat k × TC.Dat k),
        (regState (X := Fin D × P.Mem) (R := R) i w (g p) (g p)).re := by
    rw [envPairState, Matrix.trace_sum, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, pairState, Matrix.of_apply, Complex.re_sum, g]
  rw [htr]
  have hnn : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
      0 ≤ (regState (X := Fin D × P.Mem) (R := R) i w c c).re := fun c =>
    (Complex.nonneg_iff.mp ((regState_posSemidef (X := Fin D × P.Mem) (R := R) i w).diag_nonneg)).1
  calc ∑ p : Fin 2 × (TC.Dat k × TC.Dat k),
        (regState (X := Fin D × P.Mem) (R := R) i w (g p) (g p)).re
      = ∑ c ∈ Finset.univ.image g,
          (regState (X := Fin D × P.Mem) (R := R) i w c c).re :=
        (Finset.sum_image (f := fun c =>
          (regState (X := Fin D × P.Mem) (R := R) i w c c).re)
          (s := Finset.univ) fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
          (regState (X := Fin D × P.Mem) (R := R) i w c c).re :=
        Finset.sum_le_univ_sum_of_nonneg hnn
    _ = (regState (X := Fin D × P.Mem) (R := R) i w).trace.re := by
        simp [Matrix.trace, Complex.re_sum]
    _ = ∑ ω, ‖w ω‖ ^ 2 := by
        rw [trace_regState, Complex.ofReal_re]

private theorem fin2_add_eq_iff (h h' f : Fin 2) : h + f = h' ↔ h = h' + f := by
  fin_cases h <;> fin_cases h' <;> fin_cases f <;> decide

private theorem flipWire_mulVec_lvl (S : TC.Sectors k D) (x₀ y₀ : TC.Path) (f : Fin 2)
    (Rm Gm : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) (v : Fin D → ℂ)
    (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k) :
    ∑ d : Fin D, LC.flipWire S x₀ y₀ f Rm Gm a b (S.lvl x' h' d') d * v d =
      if x' = y₀ then
        Rm h' d' a * ∑ d : TC.Dat k, Gm (h' + f) b d * v (S.lvl x₀ (h' + f) d)
      else 0 := by
  have hentry : ∀ (x : TC.Path) (h_in : Fin 2) (d : TC.Dat k),
      LC.flipWire S x₀ y₀ f Rm Gm a b (S.lvl x' h' d') (S.lvl x h_in d) =
        if x' = y₀ ∧ x = x₀ ∧ h_in = h' + f then Rm h' d' a * Gm (h' + f) b d else 0 := by
    intro x h_in d
    unfold LC.flipWire
    rw [Matrix.sum_apply]
    simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
    have hmul : ∀ h : Fin 2,
        (if y₀ = x' ∧ x₀ = x then (1 : ℂ) else 0) *
          ((if h + f = h' ∧ h = h_in then (1 : ℂ) else 0) *
            (Rm (h + f) * Matrix.single a b (1 : ℂ) * Gm h) d' d) =
        if h = h' + f then
          if x' = y₀ ∧ x = x₀ ∧ h_in = h' + f then
            (Rm h' * Matrix.single a b (1 : ℂ) * Gm (h' + f)) d' d
          else 0
        else 0 := by
      intro h
      simp only [fin2_add_eq_iff]
      by_cases hh : h = h' + f
      · subst hh
        have heq : h' + f + f = h' := (fin2_add_eq_iff (h' + f) h' f).mpr rfl
        rw [heq]
        by_cases hx : x' = y₀ ∧ x = x₀ ∧ h_in = h' + f
        · obtain ⟨rfl, rfl, rfl⟩ := hx; simp
        · simp only [if_pos rfl, if_neg hx]
          by_cases h1 : y₀ = x' ∧ x₀ = x
          · have h2 : h' + f ≠ h_in := fun h2 => hx ⟨h1.1.symm, h1.2.symm, h2.symm⟩
            simp [h1, h2]
          · simp [h1]
      · simp [hh]
    simp_rw [hmul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    split_ifs
    · rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
        · intro h0; exact absurd (Finset.mem_univ a) h0
      · intro c _ hc
        have : (Rm h' * Matrix.single a b (1 : ℂ)) d' c = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun c' _ => by simp [Matrix.single_apply, Ne.symm hc]
        rw [this, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ b) h0
    · rfl
  rw [S.sum_eq]
  have hun : ∑ j : Fin (D - 6 * 2 ^ k),
      LC.flipWire S x₀ y₀ f Rm Gm a b (S.lvl x' h' d') (S.unusedLvl j) * v (S.unusedLvl j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [LC.flipWire, Matrix.sum_apply]
  rw [hun, add_zero]
  simp_rw [hentry]
  by_cases hx' : x' = y₀
  · subst hx'
    rw [if_pos rfl, Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single (h' + f)]
      · simp only [true_and, and_self, ↓reduceIte, Finset.mul_sum, mul_assoc]
      · intro h_in _ hh; simp [hh]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro x _ hx
      exact Finset.sum_eq_zero fun h_in _ => Finset.sum_eq_zero fun d _ => by simp [hx]
    · intro h0; exact absurd (Finset.mem_univ x₀) h0
  · rw [if_neg hx']
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun h_in _ =>
      Finset.sum_eq_zero fun d _ => by simp [hx']

private theorem flipWire_unusedLvl (S : TC.Sectors k D) (x₀ y₀ : TC.Path) (f : Fin 2)
    (Rm Gm : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) (j : Fin (D - 6 * 2 ^ k)) (d : Fin D) :
    LC.flipWire S x₀ y₀ f Rm Gm a b (S.unusedLvl j) d = 0 := by
  simp [LC.flipWire, Matrix.sum_apply]

private theorem star_amp2_mul_self (k : ℕ) :
    star (LC.amp2 k) * LC.amp2 k = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ := by
  rw [LC.amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)]

private theorem pathState_apply (S : TC.Sectors k D) (x : TC.Path)
    (G : Fin 2 → CMatrix (TC.Dat k)) (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (a b : TC.Dat k) :
    pathState P S x G w a b =
      ∑ h : Fin 2, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (∑ d : TC.Dat k, G h a d * w ((S.lvl x h d, m), y, κ)) *
          star (∑ d' : TC.Dat k, G h b d' * w ((S.lvl x h d', m), y, κ)) := by
  unfold pathState
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, star_sum, star_mul']
  calc ∑ d' : TC.Dat k, ∑ d : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          G h a d * (w ((S.lvl x h d, m), y, κ) * star (w ((S.lvl x h d', m), y, κ))) *
            star (G h b d')
      = ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
          ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ∑ d : TC.Dat k,
            G h a d * w ((S.lvl x h d, m), y, κ) *
              (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) := by
        refine Finset.sum_congr rfl fun d' _ => ?_
        have hswap : ∀ (d : TC.Dat k),
            ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              G h a d * (w ((S.lvl x h d, m), y, κ) * star (w ((S.lvl x h d', m), y, κ))) *
                star (G h b d') =
            ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              G h a d * w ((S.lvl x h d, m), y, κ) *
                (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) :=
          fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [hswap]
        calc ∑ d : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              G h a d * w ((S.lvl x h d, m), y, κ) *
                (star (G h b d') * star (w ((S.lvl x h d', m), y, κ)))
            = ∑ m : P.Mem, ∑ d : TC.Dat k, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              G h a d * w ((S.lvl x h d, m), y, κ) *
                (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) := Finset.sum_comm
          _ = ∑ m : P.Mem, ∑ y : R, ∑ d : TC.Dat k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              G h a d * w ((S.lvl x h d, m), y, κ) *
                (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ∑ d' : TC.Dat k, ∑ d : TC.Dat k,
            G h a d * w ((S.lvl x h d, m), y, κ) *
              (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) := by
        calc ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ d : TC.Dat k,
                G h a d * w ((S.lvl x h d, m), y, κ) *
                  (star (G h b d') * star (w ((S.lvl x h d', m), y, κ)))
            = ∑ m : P.Mem, ∑ d' : TC.Dat k, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ d : TC.Dat k,
                G h a d * w ((S.lvl x h d, m), y, κ) *
                  (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) := Finset.sum_comm
          _ = ∑ m : P.Mem, ∑ y : R, ∑ d' : TC.Dat k, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ d : TC.Dat k,
                G h a d * w ((S.lvl x h d, m), y, κ) *
                  (star (G h b d') * star (w ((S.lvl x h d', m), y, κ))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.sum_comm]

/-- **[H6] at `A`, per sign** (`eq:conditional`): at `τ = 0`, the pair `(u, v)` of an ordinary
call of box `A` with sign `f` has the subnormalized state
`(1/(2n)) ((1-p) ρ ⊗ I + I ⊗ σ)`, where `ρ`, `σ` are the data states of the input `w` on the paths
`0` and `1`.  The vector `w` is arbitrary with register `i` blank: for `w` a record-projected
history this is the state conditional on the earlier records. -/
theorem pairState_A (S : TC.Sectors k D) {p : ℝ} (hp : p ≤ 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i : Fin P.L}
    (hi : P.pattern i = false) {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hw : ∀ ω, ω.2.2 i ≠ none → w ω = 0) (f : Fin 2) :
    pairState P i f (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w) =
      ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ •
        (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) w ⊗ₖ (1 : CMatrix (TC.Dat k))) +
          (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) w) := by
  have hslot : ∀ (u v : TC.Dat k) (d' : Fin D) (m : P.Mem) (y : R)
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
          ((d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) =
        ∑ d : Fin D, LC.branchA2 S p θ (.ord f u v) d' d * w ((d, m), y, κ) := by
    intro u v d' m y κ hκ
    rw [LC.slotOp_mulVec_apply, Function.update_self, Option.elim_some, Function.update_idem,
      show Function.update κ i none = κ from funext fun j =>
        dite (j = i) (fun hj => by rw [hj, Function.update_self, hκ])
          (fun hj => Function.update_of_ne hj none κ)]
    simp only [TC.Protocol.slotKraus, hi, sideLab, TC.Protocol.boxKraus_false_inl]
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p 0 H Y θ (l := .ord f u v) rfl]
  have hact_lvl : ∀ (u v : TC.Dat k) (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k)
      (m : P.Mem) (y : R) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
          ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) =
        match x' with
        | .zero => LC.amp2 k * (LC.gate2 θ.U h' d' u * w ((S.lvl .one (h' + f) v, m), y, κ))
        | .one => LC.amp2 k * (Real.sqrt (1 - p) : ℂ) *
            ((LC.gate2 θ.G h')ᴴ d' v * w ((S.lvl .zero (h' + f) u, m), y, κ))
        | .bot => 0 := by
    intro u v x' h' d' m y κ hκ
    rw [hslot u v (S.lvl x' h' d') m y κ hκ]
    simp only [LC.branchA2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    rw [flipWire_mulVec_lvl, flipWire_mulVec_lvl]
    cases x' <;> simp [Matrix.one_apply, mul_left_comm]
  have hact_un : ∀ (u v : TC.Dat k) (j : Fin (D - 6 * 2 ^ k))
      (m : P.Mem) (y : R) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
          ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) = 0 := by
    intro u v j m y κ hκ
    rw [hslot u v (S.unusedLvl j) m y κ hκ]
    exact Finset.sum_eq_zero fun d _ => by
      simp [LC.branchA2, flipWire_unusedLvl]
  have hp_sq : (Real.sqrt (1 - p) : ℂ) * star (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hp)]
  have hamp : LC.amp2 k * star (LC.amp2 k) = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ := by
    rw [mul_comm]; exact star_amp2_mul_self k
  have hGG : ∀ (h' : Fin 2) (v v' : TC.Dat k),
      ∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v') =
        (1 : CMatrix (TC.Dat k)) v v' := by
    intro h' v v'
    have hunit := congrFun (congrFun (LC.gate2_mul_conjTranspose θ.G h') v') v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit ⊢
    calc ∑ d' : TC.Dat k, (LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v')
        = ∑ d' : TC.Dat k, LC.gate2 θ.G h' v' d' * star (LC.gate2 θ.G h' v d') :=
          Finset.sum_congr rfl fun d' _ => by simp [Matrix.conjTranspose_apply, mul_comm]
      _ = if v' = v then 1 else 0 := hunit
      _ = if v = v' then 1 else 0 := by simp [eq_comm]
  have hUU : ∀ (h' : Fin 2) (u u' : TC.Dat k),
      ∑ d' : TC.Dat k, LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u') =
        (1 : CMatrix (TC.Dat k)) u u' := by
    intro h' u u'
    have hunit := congrFun (congrFun (LC.conjTranspose_gate2_mul θ.U h') u') u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit ⊢
    calc ∑ d' : TC.Dat k, LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u')
        = ∑ d' : TC.Dat k, star (LC.gate2 θ.U h' d' u') * LC.gate2 θ.U h' d' u :=
          Finset.sum_congr rfl fun d' _ => mul_comm _ _
      _ = if u' = u then 1 else 0 := hunit
      _ = if u = u' then 1 else 0 := by simp [eq_comm]
  have hshift : ∀ g : Fin 2 → ℂ, ∑ h' : Fin 2, g (h' + f) = ∑ h : Fin 2, g h := fun g =>
    Fintype.sum_equiv (Equiv.addRight f) (fun h' => g (h' + f)) g fun _ => rfl
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [pairState, regState, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [S.sum_eq]
  have hun : ∑ j : Fin (D - 6 * 2 ^ k), ∑ m : P.Mem, ∑ y : R,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if κ i = none then
          (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
            ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
          star ((LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
            ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
        else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun κ _ => by
        split_ifs with hκ
        · rw [hact_un u v j m y κ hκ, zero_mul]
        · rfl
  rw [hun, add_zero]
  have hpath : ∀ x' : TC.Path,
      ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
      match x' with
      | .zero => ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
          ((1 : CMatrix (TC.Dat k)) u u' * pathState P S .one (fun _ => 1) w v v')
      | .one => ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
          (((1 - p : ℝ) : ℂ) * (pathState P S .zero (fun _ => 1) w u u' * (1 : CMatrix (TC.Dat k)) v v'))
      | .bot => 0 := by
    intro x'
    cases x' with
    | bot =>
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
        Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun κ _ => ?_
      split_ifs with hκ
      · rw [hact_lvl u v .bot h' d' m y κ hκ, zero_mul]
      · rfl
    | zero =>
      have hterm : ∀ h' d' m y κ,
          (if κ i = none then
            (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl .zero h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl .zero h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            ((LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u')) *
              (w ((S.lvl .one (h' + f) v, m), y, κ) *
                star (w ((S.lvl .one (h' + f) v', m), y, κ)))) := by
        intro h' d' m y κ
        by_cases hκ : κ i = none
        · rw [if_pos hκ, hact_lvl u v .zero h' d' m y κ hκ, hact_lvl u' v' .zero h' d' m y κ hκ]
          simp only [star_mul']
          rw [← hamp]; ring
        · rw [if_neg hκ, hw ((S.lvl .one (h' + f) v, m), y, κ) hκ]; simp
      simp_rw [hterm]
      rw [show (∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
            ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
              ((LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u')) *
                (w ((S.lvl .one (h' + f) v, m), y, κ) *
                  star (w ((S.lvl .one (h' + f) v', m), y, κ))))) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
              ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u')) *
                (w ((S.lvl .one (h' + f) v, m), y, κ) *
                  star (w ((S.lvl .one (h' + f) v', m), y, κ))) by
        simp_rw [← Finset.mul_sum]]
      congr 1
      have hfac : ∀ h' : Fin 2,
          ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (LC.gate2 θ.U h' d' u * star (LC.gate2 θ.U h' d' u')) *
              (w ((S.lvl .one (h' + f) v, m), y, κ) *
                star (w ((S.lvl .one (h' + f) v', m), y, κ))) =
          (1 : CMatrix (TC.Dat k)) u u' *
            ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              w ((S.lvl .one (h' + f) v, m), y, κ) *
                star (w ((S.lvl .one (h' + f) v', m), y, κ)) := by
        intro h'
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hUU h' u u']
      simp_rw [hfac]
      rw [← Finset.mul_sum]
      congr 1
      rw [hshift (fun h => ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        w ((S.lvl .one h v, m), y, κ) * star (w ((S.lvl .one h v', m), y, κ))), pathState_apply]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun κ _ => ?_
      simp [Matrix.one_apply]
    | one =>
      have hterm : ∀ h' d' m y κ,
          (if κ i = none then
            (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl .one h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w)
              ((S.lvl .one h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) *
            (((LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v')) *
              (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                star (w ((S.lvl .zero (h' + f) u', m), y, κ))))) := by
        intro h' d' m y κ
        by_cases hκ : κ i = none
        · rw [if_pos hκ, hact_lvl u v .one h' d' m y κ hκ, hact_lvl u' v' .one h' d' m y κ hκ]
          simp only [star_mul']
          rw [← hamp, ← hp_sq]; ring
        · rw [if_neg hκ, hw ((S.lvl .zero (h' + f) u, m), y, κ) hκ]; simp
      simp_rw [hterm]
      rw [show (∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
            ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) *
              (((LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v')) *
                (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                  star (w ((S.lvl .zero (h' + f) u', m), y, κ)))))) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ * (((1 - p : ℝ) : ℂ) *
            ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
              ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ((LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v')) *
                (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                  star (w ((S.lvl .zero (h' + f) u', m), y, κ)))) by
        simp_rw [← Finset.mul_sum]]
      congr 2
      have hfac : ∀ h' : Fin 2,
          ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((LC.gate2 θ.G h')ᴴ d' v * star ((LC.gate2 θ.G h')ᴴ d' v')) *
              (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                star (w ((S.lvl .zero (h' + f) u', m), y, κ))) =
          (∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            w ((S.lvl .zero (h' + f) u, m), y, κ) *
              star (w ((S.lvl .zero (h' + f) u', m), y, κ))) *
            (1 : CMatrix (TC.Dat k)) v v' := by
        intro h'
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hGG h' v v', mul_comm]
      simp_rw [hfac]
      rw [← Finset.sum_mul]
      congr 1
      rw [hshift (fun h => ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        w ((S.lvl .zero h u, m), y, κ) * star (w ((S.lvl .zero h u', m), y, κ))), pathState_apply]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun κ _ => ?_
      simp [Matrix.one_apply]
  have huniv_path : (Finset.univ : Finset TC.Path) = {.zero, .one, .bot} := by decide
  rw [huniv_path]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  rw [hpath .zero, hpath .one, hpath .bot]
  ring

/-- **[H6] at `B`, per sign**: the pair `(u, v)` of an ordinary call of box `B` with sign `f` has
the subnormalized state `(1/(2n)) (ρ ⊗ I + I ⊗ σ)`, where `σ = ∑_h G_h σ_h G_h†` includes the
rotation `G_h` of the return path. -/
theorem pairState_B (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i : Fin P.L} (hi : P.pattern i = true)
    {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ} (hw : ∀ ω, ω.2.2 i ≠ none → w ω = 0)
    (f : Fin 2) :
    pairState P i f (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w) =
      ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ •
        (pathState P S .zero (fun _ => 1) w ⊗ₖ (1 : CMatrix (TC.Dat k)) +
          (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (LC.gate2 θ.G) w) := by
  have hslot : ∀ (u v : TC.Dat k) (d' : Fin D) (m : P.Mem) (y : R)
      (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
          ((d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) =
        ∑ d : Fin D, LC.branchB2 S θ (.ord f u v) d' d * w ((d, m), y, κ) := by
    intro u v d' m y κ hκ
    rw [LC.slotOp_mulVec_apply, Function.update_self, Option.elim_some, Function.update_idem,
      show Function.update κ i none = κ from funext fun j =>
        dite (j = i) (fun hj => by rw [hj, Function.update_self, hκ])
          (fun hj => Function.update_of_ne hj none κ)]
    simp only [TC.Protocol.slotKraus, hi, sideLab, TC.Protocol.boxKraus_true_inr,
      LC.krausOf_boxB2]
  have hact_lvl : ∀ (u v : TC.Dat k) (x' : TC.Path) (h' : Fin 2) (d' : TC.Dat k)
      (m : P.Mem) (y : R) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
          ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) =
        match x' with
        | .zero => LC.amp2 k * (LC.gate2 θ.V h' d' u *
            ∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ))
        | .one => LC.amp2 k * ((1 : CMatrix (TC.Dat k)) d' v * w ((S.lvl .zero (h' + f) u, m), y, κ))
        | .bot => 0 := by
    intro u v x' h' d' m y κ hκ
    rw [hslot u v (S.lvl x' h' d') m y κ hκ]
    simp only [LC.branchB2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    rw [flipWire_mulVec_lvl, flipWire_mulVec_lvl]
    cases x' <;> simp [Matrix.one_apply]
  have hact_un : ∀ (u v : TC.Dat k) (j : Fin (D - 6 * 2 ^ k))
      (m : P.Mem) (y : R) (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), κ i = none →
      (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
          ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) = 0 := by
    intro u v j m y κ hκ
    rw [hslot u v (S.unusedLvl j) m y κ hκ]
    exact Finset.sum_eq_zero fun d _ => by
      simp [LC.branchB2, flipWire_unusedLvl]
  have hamp : LC.amp2 k * star (LC.amp2 k) = ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ := by
    rw [mul_comm]; exact star_amp2_mul_self k
  have hVV : ∀ (h' : Fin 2) (u u' : TC.Dat k),
      ∑ d' : TC.Dat k, LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u') =
        (1 : CMatrix (TC.Dat k)) u u' := by
    intro h' u u'
    have hunit := congrFun (congrFun (LC.conjTranspose_gate2_mul θ.V h') u') u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit ⊢
    calc ∑ d' : TC.Dat k, LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u')
        = ∑ d' : TC.Dat k, star (LC.gate2 θ.V h' d' u') * LC.gate2 θ.V h' d' u :=
          Finset.sum_congr rfl fun d' _ => mul_comm _ _
      _ = if u' = u then 1 else 0 := hunit
      _ = if u = u' then 1 else 0 := by simp [eq_comm]
  have hshift : ∀ g : Fin 2 → ℂ, ∑ h' : Fin 2, g (h' + f) = ∑ h : Fin 2, g h := fun g =>
    Fintype.sum_equiv (Equiv.addRight f) (fun h' => g (h' + f)) g fun _ => rfl
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [pairState, regState, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [S.sum_eq]
  have hun : ∑ j : Fin (D - 6 * 2 ^ k), ∑ m : P.Mem, ∑ y : R,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if κ i = none then
          (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
            ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
          star ((LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
            ((S.unusedLvl j, m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
        else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun κ _ => by
        split_ifs with hκ
        · rw [hact_un u v j m y κ hκ, zero_mul]
        · rfl
  rw [hun, add_zero]
  have hpath : ∀ x' : TC.Path,
      ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
        ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if κ i = none then
            (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl x' h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
      match x' with
      | .zero => ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
          ((1 : CMatrix (TC.Dat k)) u u' * pathState P S .one (LC.gate2 θ.G) w v v')
      | .one => ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
          (pathState P S .zero (fun _ => 1) w u u' * (1 : CMatrix (TC.Dat k)) v v')
      | .bot => 0 := by
    intro x'
    cases x' with
    | bot =>
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
        Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun κ _ => ?_
      split_ifs with hκ
      · rw [hact_lvl u v .bot h' d' m y κ hκ, zero_mul]
      · rfl
    | zero =>
      have hterm : ∀ h' d' m y κ,
          (if κ i = none then
            (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl .zero h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl .zero h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            ((LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u')) *
              ((∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ)) *
                star (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v' d * w ((S.lvl .one (h' + f) d, m), y, κ)))) := by
        intro h' d' m y κ
        by_cases hκ : κ i = none
        · rw [if_pos hκ, hact_lvl u v .zero h' d' m y κ hκ, hact_lvl u' v' .zero h' d' m y κ hκ]
          simp only [star_mul']
          rw [← hamp]; ring
        · rw [if_neg hκ]
          have h0 : ∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ) = 0 :=
            Finset.sum_eq_zero fun d _ => by rw [hw ((S.lvl .one (h' + f) d, m), y, κ) hκ, mul_zero]
          rw [h0]; simp
      simp_rw [hterm]
      rw [show (∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
            ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
              ((LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u')) *
                ((∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ)) *
                  star (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v' d * w ((S.lvl .one (h' + f) d, m), y, κ))))) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
              ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u')) *
                ((∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ)) *
                  star (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v' d * w ((S.lvl .one (h' + f) d, m), y, κ))) by
        simp_rw [← Finset.mul_sum]]
      congr 1
      have hfac : ∀ h' : Fin 2,
          ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (LC.gate2 θ.V h' d' u * star (LC.gate2 θ.V h' d' u')) *
              ((∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ)) *
                star (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v' d * w ((S.lvl .one (h' + f) d, m), y, κ))) =
          (1 : CMatrix (TC.Dat k)) u u' *
            ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v d * w ((S.lvl .one (h' + f) d, m), y, κ)) *
                star (∑ d : TC.Dat k, LC.gate2 θ.G (h' + f) v' d * w ((S.lvl .one (h' + f) d, m), y, κ)) := by
        intro h'
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hVV h' u u']
      simp_rw [hfac]
      rw [← Finset.mul_sum]
      congr 1
      rw [hshift (fun h => ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (∑ d : TC.Dat k, LC.gate2 θ.G h v d * w ((S.lvl .one h d, m), y, κ)) *
          star (∑ d : TC.Dat k, LC.gate2 θ.G h v' d * w ((S.lvl .one h d, m), y, κ))),
        pathState_apply]
    | one =>
      have hterm : ∀ h' d' m y κ,
          (if κ i = none then
            (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl .one h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u v)))) *
            star ((LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w)
              ((S.lvl .one h' d', m), y, Function.update κ i (some (sideLab (P.pattern i) (.ord f u' v')))))
          else 0) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            (((1 : CMatrix (TC.Dat k)) d' v * star ((1 : CMatrix (TC.Dat k)) d' v')) *
              (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                star (w ((S.lvl .zero (h' + f) u', m), y, κ)))) := by
        intro h' d' m y κ
        by_cases hκ : κ i = none
        · rw [if_pos hκ, hact_lvl u v .one h' d' m y κ hκ, hact_lvl u' v' .one h' d' m y κ hκ]
          simp only [star_mul']
          rw [← hamp]; ring
        · rw [if_neg hκ, hw ((S.lvl .zero (h' + f) u, m), y, κ) hκ]; simp
      simp_rw [hterm]
      rw [show (∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
            ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
              (((1 : CMatrix (TC.Dat k)) d' v * star ((1 : CMatrix (TC.Dat k)) d' v')) *
                (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                  star (w ((S.lvl .zero (h' + f) u', m), y, κ))))) =
          ((2 * 2 ^ k : ℝ) : ℂ)⁻¹ *
            ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R,
              ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ((1 : CMatrix (TC.Dat k)) d' v * star ((1 : CMatrix (TC.Dat k)) d' v')) *
                (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                  star (w ((S.lvl .zero (h' + f) u', m), y, κ))) by
        simp_rw [← Finset.mul_sum]]
      congr 1
      have h11 : ∑ d' : TC.Dat k, (1 : CMatrix (TC.Dat k)) d' v * star ((1 : CMatrix (TC.Dat k)) d' v') =
          (1 : CMatrix (TC.Dat k)) v v' := by
        rw [Finset.sum_eq_single v]
        · simp [Matrix.one_apply]
        · intro d' _ hd'; simp [Matrix.one_apply, hd']
        · intro h0; exact absurd (Finset.mem_univ v) h0
      have hfac : ∀ h' : Fin 2,
          ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ((1 : CMatrix (TC.Dat k)) d' v * star ((1 : CMatrix (TC.Dat k)) d' v')) *
              (w ((S.lvl .zero (h' + f) u, m), y, κ) *
                star (w ((S.lvl .zero (h' + f) u', m), y, κ))) =
          (∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            w ((S.lvl .zero (h' + f) u, m), y, κ) *
              star (w ((S.lvl .zero (h' + f) u', m), y, κ))) *
            (1 : CMatrix (TC.Dat k)) v v' := by
        intro h'
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, h11, mul_comm]
      simp_rw [hfac]
      rw [← Finset.sum_mul]
      congr 1
      rw [hshift (fun h => ∑ m : P.Mem, ∑ y : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        w ((S.lvl .zero h u, m), y, κ) * star (w ((S.lvl .zero h u', m), y, κ))), pathState_apply]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun κ _ => ?_
      simp [Matrix.one_apply]
  have huniv_path : (Finset.univ : Finset TC.Path) = {.zero, .one, .bot} := by decide
  rw [huniv_path]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  rw [hpath .zero, hpath .one, hpath .bot]
  ring

/-- **[H6] at `A`** (plan `conditional_env_state`): at `τ = 0` the environment pair of an
ordinary call of `A` has the subnormalized state `(1-p) ρ ⊗ I/n + I/n ⊗ σ`. -/
theorem conditional_env_state_A (S : TC.Sectors k D) {p : ℝ} (hp : p ≤ 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i : Fin P.L}
    (hi : P.pattern i = false) {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hw : ∀ ω, ω.2.2 i ≠ none → w ω = 0) :
    envPairState P i (LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i *ᵥ w) =
      ((2 ^ k : ℝ) : ℂ)⁻¹ •
        (((1 - p : ℝ) : ℂ) • (pathState P S .zero (fun _ => 1) w ⊗ₖ (1 : CMatrix (TC.Dat k))) +
          (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (fun _ => 1) w) := by
  unfold envPairState
  rw [Fin.sum_univ_two, pairState_A P S hp H Y θ VB hi hw 0, pairState_A P S hp H Y θ VB hi hw 1,
    ← add_smul]
  congr 1
  have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  push_cast
  field_simp [h2]
  ring

/-- **[H6] at `B`** (plan `conditional_env_state`): the environment pair of an ordinary call of
`B` has the subnormalized state `ρ ⊗ I/n + I/n ⊗ σ`, `σ` including `G_h`. -/
theorem conditional_env_state_B (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i : Fin P.L} (hi : P.pattern i = true)
    {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ} (hw : ∀ ω, ω.2.2 i ≠ none → w ω = 0) :
    envPairState P i (LC.slotOp P R VA (LC.boxB2 S θ) i *ᵥ w) =
      ((2 ^ k : ℝ) : ℂ)⁻¹ •
        (pathState P S .zero (fun _ => 1) w ⊗ₖ (1 : CMatrix (TC.Dat k)) +
          (1 : CMatrix (TC.Dat k)) ⊗ₖ pathState P S .one (LC.gate2 θ.G) w) := by
  unfold envPairState
  rw [Fin.sum_univ_two, pairState_B P S θ VA hi hw 0, pairState_B P S θ VA hi hw 1, ← add_smul]
  congr 1
  have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  push_cast
  field_simp [h2]
  ring

end PairState

/-! ### The law of the sample -/

section Law

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R] (des : Design (TC.Dat k))
  (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)

/-- The sample-projected history at time `t` (`devHistory` of `sampleDevice`). -/
abbrev recHistory (ψ : In × R → ℂ) (r : SampleSeq P.L des) (t : ℕ) :
    LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devHistory P (sampleDevice P.L des) VA VB ψ r t

/-- The sample-projected output `Π_r 𝒲 v` (`devFinal` of `sampleDevice`). -/
abbrev recFinal (ψ : In × R → ℂ) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devFinal P (sampleDevice P.L des) VA VB ψ r

/-- **The law of the sample** (plan `recordLaw`): `P(r) = ‖Π_r 𝒲 v‖²` in the run of `P` with the
boxes `VA`, `VB` on the unit input `ψ`. -/
abbrev recordLaw (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Records P.L (fun _ => SampleRec des) :=
  devLaw P (sampleDevice P.L des) VA VB hA hB ψ hψ

/-- The registers `j ≥ i` (in particular register `i`) of the sample-projected history at time
`i` are blank: the hypothesis `hw` of [H6]. -/
theorem recHistory_blank (ψ : In × R → ℂ) (r : SampleSeq P.L des) (i : Fin P.L) :
    ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k), ω.2.2 i ≠ none →
      recHistory P des VA VB ψ r i ω = 0 :=
  fun _ hω => devHistory_blank P (sampleDevice P.L des) VA VB ψ r (t := (i : ℕ)) (j := i) le_rfl hω

/-- Cancel backwards for the sample: prefix probabilities are squared norms of
sample-projected histories. -/
theorem recordLaw_prefixMass (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℕ) (r : SampleSeq P.L des) :
    (recordLaw P des VA VB hA hB ψ hψ).prefixMass t r =
      ∑ ω, ‖recHistory P des VA VB ψ r t ω‖ ^ 2 :=
  devLaw_prefixMass P (sampleDevice P.L des) VA VB hA hB ψ hψ t r

/-- **`recordLaw_cond`** (plan): the conditional law of the record of slot `i` given the earlier
records, computed from the prefix states. -/
theorem recordLaw_cond (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (x : SampleRec des) (r : SampleSeq P.L des) :
    (recordLaw P des VA VB hA hB ψ hψ).condProb i {r' | r' i = x} r =
      (∑ ω, ‖recHistory P des VA VB ψ (Function.update r i x) ((i : ℕ) + 1) ω‖ ^ 2) /
        ∑ ω, ‖recHistory P des VA VB ψ r i ω‖ ^ 2 :=
  devLaw_cond P (sampleDevice P.L des) VA VB hA hB ψ hψ i x r

private theorem trace_kron_one_right (E : CMatrix (TC.Dat k))
    (M : CMatrix (TC.Dat k × TC.Dat k)) :
    ((E ⊗ₖ (1 : CMatrix (TC.Dat k))) * M).trace = (E * QIT.partialTraceB M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, QIT.partialTraceB, Fintype.sum_prod_type]
  calc ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
        E u u' * (if v = v' then 1 else 0) * M (u', v') (u, v)
      = ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, E u u' * M (u', v) (u, v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hv'; simp [Ne.symm hv']
        · intro h0; exact absurd (Finset.mem_univ v) h0
    _ = ∑ u : TC.Dat k, ∑ u' : TC.Dat k, E u u' * ∑ v : TC.Dat k, M (u', v) (u, v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u' _ => by rw [Finset.mul_sum]

private theorem trace_kron_one_left (E : CMatrix (TC.Dat k))
    (M : CMatrix (TC.Dat k × TC.Dat k)) :
    (((1 : CMatrix (TC.Dat k)) ⊗ₖ E) * M).trace = (E * QIT.partialTraceA M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, QIT.partialTraceA, Fintype.sum_prod_type]
  calc ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
        (if u = u' then 1 else 0) * E v v' * M (u', v') (u, v)
      = ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k, E v v' * M (u, v') (u, v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hu'; simp [Ne.symm hu']
        · intro h0; exact absurd (Finset.mem_univ u) h0
    _ = ∑ v : TC.Dat k, ∑ u : TC.Dat k, ∑ v' : TC.Dat k, E v v' * M (u, v') (u, v) :=
        Finset.sum_comm
    _ = ∑ v : TC.Dat k, ∑ v' : TC.Dat k, E v v' * ∑ u : TC.Dat k, M (u, v') (u, v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v' _ => by rw [Finset.mul_sum]

private theorem trace_povm_mul_im_eq_zero (des : Design (TC.Dat k)) (ku : Fin des.K)
    {ρ : CMatrix (TC.Dat k)} (hρ : ρ.IsHermitian) :
    (des.povm ku * ρ).trace.im = 0 := by
  rw [des.trace_povm_mul]
  have hre : (star (des.g ku) ⬝ᵥ (ρ *ᵥ des.g ku)).im = 0 :=
    hρ.im_star_dotProduct_mulVec_self (des.g ku)
  simp only [Complex.mul_im, Complex.natCast_im, Complex.ofReal_im, hre, mul_zero, zero_mul,
    add_zero]

private theorem partialTraceB_isHermitian {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.IsHermitian) :
    (QIT.partialTraceB M).IsHermitian := by
  ext u u'
  simp only [Matrix.conjTranspose_apply, QIT.partialTraceB, star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := congrFun (congrFun hM.eq (u, v)) (u', v)
  simpa [Matrix.conjTranspose_apply] using this

private theorem partialTraceA_isHermitian {M : CMatrix (TC.Dat k × TC.Dat k)} (hM : M.IsHermitian) :
    (QIT.partialTraceA M).IsHermitian := by
  ext v v'
  simp only [Matrix.conjTranspose_apply, QIT.partialTraceA, star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := congrFun (congrFun hM.eq (u, v)) (u, v')
  simpa [Matrix.conjTranspose_apply] using this

/-- **The probability of a sampled outcome** at slot `i` given the earlier records (unnormalized):
`P(r_{<i}, (ku, kv)) = ½ Tr ((E_{ku} ⊗ E_{kv}) Π)`, where `Π` is the environment pair state of
the slot output (the fair coin, then the two design measurements). -/
theorem recordLaw_prefixMass_some (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (ku kv : Fin des.K) :
    (recordLaw P des VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) *
        envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)).trace.re := by
  rw [recordLaw, devLaw_prefixMass_succ]
  set v := LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i
  have hv_side : ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      (∀ l : LC.Lab2 k, ω.2.2 i ≠ some (sideLab (P.pattern i) l)) → v ω = 0 := by
    intro ⟨⟨d, m⟩, y, κ⟩ hω
    change (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i) ((d, m), y, κ) = 0
    rw [LC.slotOp_mulVec_apply]
    cases hκ : κ i with
    | none => simp
    | some l =>
      simp only [Option.elim_some]
      cases hb : P.pattern i
      · cases l with
        | inl l => exact (hω l (by rw [hb]; exact hκ)).elim
        | inr l => simp [TC.Protocol.slotKraus, hb]
      · cases l with
        | inl l => simp [TC.Protocol.slotKraus, hb]
        | inr l => exact (hω l (by rw [hb]; exact hκ)).elim
  have hreg_of_ord : ∀ (c₁ c₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (s : Bool) (f : Fin 2)
      (u₀ v₀ : TC.Dat k), ordPart c₁ = some (s, f, u₀, v₀) → s ≠ P.pattern i →
      regState (X := Fin D × P.Mem) (R := R) i v c₁ c₂ = 0 := by
    intro c₁ c₂ s f u₀ v₀ hc hs
    simp only [regState, Matrix.of_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with hκ
    · have hv0 : v (ω.1, ω.2.1, Function.update ω.2.2 i c₁) = 0 := by
        apply hv_side
        intro l hl
        simp only [Function.update_self] at hl
        rw [(ordPart_eq_some_iff c₁ s f u₀ v₀).mp hc] at hl
        have := Option.some.inj hl
        cases s <;> cases hb : P.pattern i <;> simp_all [sideLab]
      rw [hv0, zero_mul]
    · rfl
  have hC : ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
        regState (X := Fin D × P.Mem) (R := R) i v).trace =
      (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply,
      Matrix.mul_apply (M := (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))),
      regKraus_some_conjTranspose_mul]
    let emb : Bool × Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
      fun p => some (sideLab p.1 (.ord p.2.1 p.2.2.1 p.2.2.2))
    have hinj : Function.Injective emb := by
      intro p q hpq
      cases hp : p.1 <;> cases hq : q.1 <;>
        simp [emb, hp, hq, sideLab] at hpq
      · exact Prod.ext (hp.trans hq.symm) (Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2))
      · exact Prod.ext (hp.trans hq.symm) (Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2))
    have hsum_emb : ∀ g : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ,
        (∀ c, ordPart c = none → g c = 0) →
        ∑ c, g c = ∑ s : Bool, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, g (emb (s, f, u, v)) := by
      intro g hg
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image fun _ _ _ _ h => hinj h]
        simp only [Fintype.sum_prod_type]
      · intro c _ hnot
        apply hg
        cases hc : ordPart c with
        | none => rfl
        | some p =>
          exfalso; apply hnot
          rcases p with ⟨s, f, u, v⟩
          exact Finset.mem_image.mpr ⟨(s, f, u, v), Finset.mem_univ _,
            ((ordPart_eq_some_iff c s f u v).mp hc).symm⟩
    rw [hsum_emb _ (fun c₁ hc₁ => Finset.sum_eq_zero fun c₂ _ => by simp [hc₁])]
    have hinner : ∀ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
        ∑ c₂, (match ordPart (emb (s, f, u₁, v₁)), ordPart c₂ with
          | some (s₁, f₁, u₁, v₁), some (s₂, f₂, u₂, v₂) =>
              if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂ else 0
          | _, _ => 0) * regState (X := Fin D × P.Mem) (R := R) i v c₂ (emb (s, f, u₁, v₁)) =
        ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
          ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
            regState (X := Fin D × P.Mem) (R := R) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)) := by
      intro s f u₁ v₁
      rw [hsum_emb _ (fun c₂ hc₂ => by simp [ordPart_sideLab, emb, hc₂])]
      simp only [emb, ordPart_sideLab]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single f]
        · simp
        · intro f₂ _ hf₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hf₂]
        · intro h0; exact absurd (Finset.mem_univ f) h0
      · intro s₂ _ hs₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hs₂]
      · intro h0; exact absurd (Finset.mem_univ s) h0
    simp_rw [hinner]
    rw [Finset.sum_eq_single (P.pattern i)]
    · rw [envPairState, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
        Fintype.sum_prod_type, pairState, Matrix.of_apply, emb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by ring
    · intro s _ hs
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u₁ _ =>
        Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun u₂ _ =>
        Finset.sum_eq_zero fun v₂ _ => ?_
      rw [hreg_of_ord _ _ s f u₂ v₂ (ordPart_sideLab s f u₂ v₂) hs, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  change ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
    regState (X := Fin D × P.Mem) (R := R) i v).trace.re = _
  rw [hC]
  have h2 : ((2 : ℂ)⁻¹) = (((2⁻¹ : ℝ) : ℂ)) := by norm_num
  rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The `u` marginal of the sampled outcomes: `∑_{kv} P(r_{<i}, (ku, kv)) = ½ Tr (E_{ku} ρ_u)`,
`ρ_u = Tr_v Π`. -/
theorem recordLaw_sum_u (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (ku : Fin des.K) :
    ∑ kv, (recordLaw P des VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm ku * QIT.partialTraceB
        (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  simp_rw [recordLaw_prefixMass_some]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
  congr 2
  rw [← Matrix.sum_mul, ← trace_kron_one_right]
  congr 2
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  rw [← Finset.mul_sum]
  have h := congrFun (congrFun des.povm_sum v) v'
  rw [Matrix.sum_apply] at h
  rw [h]

/-- The `v` marginal of the sampled outcomes: `∑_{ku} P(r_{<i}, (ku, kv)) = ½ Tr (E_{kv} ρ_v)`,
`ρ_v = Tr_u Π`. -/
theorem recordLaw_sum_v (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) (kv : Fin des.K) :
    ∑ ku, (recordLaw P des VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm kv * QIT.partialTraceA
        (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  simp_rw [recordLaw_prefixMass_some]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
  congr 2
  rw [← Matrix.sum_mul, ← trace_kron_one_left]
  congr 2
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  rw [← Finset.sum_mul]
  have h := congrFun (congrFun des.povm_sum u) u'
  rw [Matrix.sum_apply] at h
  rw [h]

/-- **The conditional mean of the `u` estimate** ([H8](2) with the fair coin), unnormalized:
`∑ₓ P(r_{<i}, x) X^u(x) = ½ Tr_v Π`. -/
theorem recordLaw_mean_estU (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) :
    ∑ x, ((recordLaw P des VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i x) : ℂ) • estU des x =
      (2⁻¹ : ℂ) • QIT.partialTraceB
        (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  set ρu := QIT.partialTraceB
    (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))
  have hρu : ρu.IsHermitian := partialTraceB_isHermitian (envPairState_posSemidef P i _).isHermitian
  rw [Fintype.sum_option, estU, smul_zero, zero_add, Fintype.sum_prod_type]
  simp_rw [estU, ← Finset.sum_smul, ← Complex.ofReal_sum, recordLaw_sum_u]
  trans ∑ ku : Fin des.K, (2⁻¹ : ℂ) • (((Fintype.card (TC.Dat k) : ℂ) * des.w ku *
      (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku))) • shadow (des.g ku))
  · refine Finset.sum_congr rfl fun ku _ => ?_
    rw [smul_smul, ← des.trace_povm_mul ρu ku]
    congr 1
    rw [Complex.ofReal_mul, show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]
    congr 1
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (trace_povm_mul_im_eq_zero des ku hρu).symm)
  · rw [← Finset.smul_sum, des.shadow_mean ρu]

/-- **The conditional mean of the `v` estimate**, unnormalized: `½ Tr_u Π` at `A`, and its
transpose at `B` (conjugated estimates). -/
theorem recordLaw_mean_estV (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) :
    ∑ x, ((recordLaw P des VA VB hA hB ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i x) : ℂ) • estV des (P.pattern i) x =
      (2⁻¹ : ℂ) • (if P.pattern i then
          (QIT.partialTraceA
            (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i)))ᵀ
        else QIT.partialTraceA
          (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  set ρv := QIT.partialTraceA
    (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))
  have hρv : ρv.IsHermitian := partialTraceA_isHermitian (envPairState_posSemidef P i _).isHermitian
  rw [Fintype.sum_option, estV, smul_zero, zero_add, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [estV, ← Finset.sum_smul, ← Complex.ofReal_sum, recordLaw_sum_v]
  have hcoef : ∀ kv : Fin des.K,
      ((2⁻¹ * (des.povm kv * ρv).trace.re : ℝ) : ℂ) =
        (2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w kv *
          (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv))) := by
    intro kv
    rw [← des.trace_povm_mul ρv kv, Complex.ofReal_mul,
      show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]
    congr 1
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (trace_povm_mul_im_eq_zero des kv hρv).symm)
  refine (Finset.sum_congr rfl fun kv _ => by rw [show ((2⁻¹ * (des.povm kv * QIT.partialTraceA
      (envPairState P i (LC.slotOp P R VA VB i *ᵥ recHistory P des VA VB ψ r i))).trace.re : ℝ) : ℂ) =
      (2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w kv *
        (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv))) from hcoef kv, mul_smul]).trans ?_
  rw [← Finset.smul_sum]
  congr 1
  cases P.pattern i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact des.shadow_mean ρv
  · simp only [↓reduceIte]
    exact des.shadow_mean_conj ρv

end Law

end

end Indefinite.LApp
