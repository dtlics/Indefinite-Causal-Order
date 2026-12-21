import Indefinite.LCFamily2
import Indefinite.LCErrorTests

/-!
# Marks given `⊥`, part A: the marks, the mixture and the reweighting (`LAppMarkCountA`)

First part of the module `LAppMarkCount` (claim [H16]); consumers import `Indefinite.LAppMarkCount`,
which re-exports this file.  This part works one call at a time and one environment record at a
time: the number `K` of marks of `A` in a record, the mark and non-mark parts of a Kraus family,
the Kraus operators of the mixture `A_p = (A + pA')/(1+p)` and the decomposition [H16](1), and the
reweighting of the histories by their marks [H16](2).  The output `⊥`, its ideal probability and
the bounds on the marks given `⊥` ([H16](3)–(5)) are in `LAppMarkCount`.

**Paper.**  Appendix `app:sampling` ("Following a marked input", `sections/sampling.tex`),
subsection "Transfer from a mark to an ordinary call" (`app:mark`): `A'` uses the same mark with
probability one on path 0, and in the expansion of the circuit with `(A + pA')/(1+p)` into
completely positive maps a term with `K` marks has at least `2^K/(1+p)^m` times its original
weight.

**Plan.**  Tier C outline Part 5.8, row `LAppMarkCount`; lower-bound appendix outline 1.D
claim [H16] with its proof notes (1), (2) (FL19: only "channel" is needed, not
mixed-unitarity) and §5.4 entry `LAppMarkCount` (`mix_as_channel`); lower-bound outline C37 (the
mark count `𝒦` of `LCMarks`).  `LCFamily2` gives the mixture box `mixA2` (`mixBoxA`,
`channel_mixA2`, `mixA2_iso`) and leaves [H16](1) to this module.

## Contents

* `isMarkRegA`, `markNumA` (`K`: the registers of a record holding `some (inl (mark f u v))`;
  the same function as `LC.isMarkReg`, `LC.markNum` of `LCMarks`, which is not a dependency),
  `markNumA_le`.
* `markKraus`, `ordKraus` (mark and non-mark parts of a Kraus family on `Lab2 k`),
  `ofKraus_ordKraus_add_markKraus` (`A = A_ord^A + A_mark`).
* `markChannel` (`A_mark`), `ordChannel` (`A_ord`: the non-mark parts of `A + pA'`),
  `krausOf_boxA2_of_isMark` (`K_l = √p K'_l` on the marks), `krausOf_mixA2_inl`,
  `krausOf_mixA2_inr_of_isMark` (every mark of `A` appears twice in `A_p`, each time with weight
  `1/(1+p)`), **`mix_as_channel`** ([H16](1): `A_p = (A_ord + 2 A_mark)/(1+p)`).
* **`mark_reweight`** ([H16](2)): `∑_ω 2^{K(ω)} |(O v_A)(ω)|² ≤ (1+p)^{#A} ∑_ω' |(O v_{A_p})(ω')|²`
  for every protocol, input and operator `O` on output ⊗ reference.

## Deviations from the plans

* `mix_as_channel` is stated for the channel of the mixture box `LC.mixA2` (which is
  `(A + pA')/(1+p)` by `LC.channel_mixA2`).  The plan's `A_ord` is not the non-mark part of `A`
  alone: the identity needs `ordChannel = A_ord^A + p A'_ord`, the non-mark parts of `A` and of
  `pA'`.  `A_mark = markChannel` is the mark part of `A`, also `p` times the mark part of `A'`.
* [H16](2) is stated as an inequality between sums with an arbitrary operator `O` on output ⊗
  reference (the plan's "weight `≥ 2^K (1+p)^{-m}` times its original weight", summed over the
  histories); `#A = P.countA` is the number of `A`-slots.

## Proof routes

* `krausOf_boxA2_of_isMark`: `LC.krausOf_boxA2` (`K_l = ∑_b Q(l, b) B_b`, `Q = biasOp τ H Y`);
  for a mark `l`, `Q(l, b) = 0` unless `b` is a mark (`biasOp = (1 - markProj) + α markProj +
  β markX` and `markX = markProj * markX * markProj` by `LC.markProj_mul_markX`,
  `LC.markX_mul_markProj`); on marks `branchA2 S p θ b = √p • branchA2 S 1 θ b`
  (`Real.sqrt_one`, `one_smul`, `smul_comm`).
* `krausOf_mixA2_inr_of_isMark`: written below (from `krausOf_boxA2_of_isMark`).
* `mix_as_channel`: `LC.channel_mixA2`, split both Kraus maps with
  `ofKraus_ordKraus_add_markKraus`, and `p • ofKraus (markKraus K') = ofKraus (markKraus K)` from
  `krausOf_boxA2_of_isMark` (`√p · conj √p = p`); then the scalars `1/(1+p)`, `p/(1+p)`.
* `mark_reweight`: on a filled record `κ = some ∘ e` the output is the protocol Kraus operator
  applied to `ψ` (`LC.final_apply_some`), and it vanishes on records with a blank register
  (`LC.final_apply_of_eq_none`).  Lift a record `e` of the `A`-circuit to records `e'` of the
  `A_p`-circuit: an `A`-label `inl l` goes to `inl (inl l)` or, when `l` is a mark, also to
  `inl (inr l)`; `B`-labels stay.  By `krausOf_mixA2_inl`, `krausOf_mixA2_inr_of_isMark` and
  `TC.Protocol.boxKraus` (a label of the wrong box gives `0` in both circuits),
  `P.kraus A_p B (e', z) = (1+p)^{-#A/2} P.kraus A B (e, z)` whenever the right side is nonzero
  (then every `A`-slot holds an `inl` label).  `outRefOp` acts fibrewise on (junk, record)
  (`LC.outRefOp`), so the same scaling holds after `O`.  There are `2^{markNumA κ}` lifts, the
  lifts of different records are disjoint, and the other records of the `A_p`-circuit only add
  nonnegative terms.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The number of marks of `A` in an environment record -/

section Count

variable {k : ℕ}

/-- `true` exactly when an environment register holds a mark of box `A`, i.e.
`some (inl (mark f u v))`; blank registers, the labels of `B` and the other labels of `A` give
`false` (the same function as `LC.isMarkReg` of `LCMarks`). -/
def isMarkRegA : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Bool
  | none => false
  | some (Sum.inl l) => l.isMark
  | some (Sum.inr _) => false

/-- **`K`**, the number of registers of the environment record `κ` that hold a mark of box `A`
(the same count as `LC.markNum` of `LCMarks`).  A run writes `inl` labels at the `A`-slots only
(the padded Kraus operators of the wrong box are `0`), so on the support of a run this is the
number of marks of `A`. -/
def markNumA {L : ℕ} (κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) : ℕ :=
  (Finset.univ.filter fun j => isMarkRegA (κ j) = true).card

/-- At most one mark per slot. -/
theorem markNumA_le {L : ℕ} (κ : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) : markNumA κ ≤ L :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin L).le

end Count

/-! ### Mark and non-mark parts of a Kraus family on `Lab2 k` -/

section Parts

variable {k : ℕ} {a b : Type*}

/-- The mark part of a Kraus family on the labels `Lab2 k`: `K l` on the mark labels, `0` on
the others. -/
def markKraus (K : LC.Lab2 k → Matrix b a ℂ) : LC.Lab2 k → Matrix b a ℂ :=
  fun l => if l.isMark = true then K l else 0

/-- The non-mark part (ordinary labels, `bot`, `unused`) of a Kraus family on `Lab2 k`. -/
def ordKraus (K : LC.Lab2 k → Matrix b a ℂ) : LC.Lab2 k → Matrix b a ℂ :=
  fun l => if l.isMark = true then 0 else K l

/-- A Kraus map is the sum of its non-mark and its mark parts. -/
theorem ofKraus_ordKraus_add_markKraus [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (K : LC.Lab2 k → Matrix b a ℂ) :
    MatrixMap.ofKraus (ordKraus K) + MatrixMap.ofKraus (markKraus K) = MatrixMap.ofKraus K := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.add_apply, TC.ofKraus_apply, TC.ofKraus_apply, TC.ofKraus_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.isMark = true <;> simp [ordKraus, markKraus, hl]

end Parts

/-! ### The mixture `A_p = (A + pA')/(1+p)` ([H16](1)) -/

section Mixture

variable {k D : ℕ} (S : TC.Sectors k D)

/-- **`A_mark`**: the mark part `ρ ↦ ∑_{l mark} K_l ρ K_lᴴ` of the channel of `A`. -/
def markChannel (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  MatrixMap.ofKraus (markKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)))

/-- **`A_ord`**: the non-mark parts of `A + pA'`,
`ρ ↦ ∑_{l not a mark} (K_l ρ K_lᴴ + p K'_l ρ K'_lᴴ)` (`K'` the Kraus operators of `A'`). -/
def ordChannel (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  MatrixMap.ofKraus (ordKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))) +
    (p : ℂ) • MatrixMap.ofKraus (ordKraus (TC.krausOf (LC.markBoxA' S τ H Y θ)))

/-- On a mark label the Kraus operator of `A` is `√p` times that of `A'`: the bias maps marks to
marks, and the mark branches of `A` carry the amplitude `√p`. -/
theorem krausOf_boxA2_of_isMark (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) {l : LC.Lab2 k}
    (hl : l.isMark = true) :
    TC.krausOf (LC.boxA2 S p τ H Y θ) l =
      (Real.sqrt p : ℂ) • TC.krausOf (LC.markBoxA' S τ H Y θ) l := by
  cases l with
  | mark f u v =>
    have hbr : ∀ (f' : Fin 2) (u' v' : TC.Dat k),
        LC.branchA2 S p θ (.mark f' u' v') =
          (Real.sqrt p : ℂ) • LC.branchA2 S 1 θ (.mark f' u' v') := by
      intro f' u' v'
      simp only [LC.branchA2, Real.sqrt_one, Complex.ofReal_one, one_smul]
      exact smul_comm _ _ _
    rw [LC.markBoxA', LC.krausOf_boxA2_mark, LC.krausOf_boxA2_mark]
    simp_rw [hbr]
    rw [smul_add, smul_comm (Real.sqrt p : ℂ) ((LC.biasCoeffs τ).1 : ℂ),
      smul_comm (Real.sqrt p : ℂ) ((LC.biasCoeffs τ).2 : ℂ)]
    refine congrArg₂ (· + ·) rfl (congrArg (((LC.biasCoeffs τ).2 : ℂ) • ·) ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v' _ => smul_comm _ _ _
  | ord _ _ _ => simp [LC.Lab2.isMark] at hl
  | bot => simp [LC.Lab2.isMark] at hl
  | unused => simp [LC.Lab2.isMark] at hl

/-- The `A`-half of the mixture: `K^{A_p}_{inl l} = (1+p)^{-1/2} K_l`. -/
theorem krausOf_mixA2_inl (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inl l) =
      (((Real.sqrt (1 + p))⁻¹ : ℝ) : ℂ) • TC.krausOf (LC.boxA2 S p τ H Y θ) l := by
  rw [LC.mixA2, TC.EnvBox.krausOf_iso, LC.mixBoxA, TC.EnvBox.kraus_mix_inl, one_div,
    Real.sqrt_inv]
  rfl

/-- **The mark of `A'` copies the mark of `A`**: on a mark label,
`K^{A_p}_{inr l} = (1+p)^{-1/2} K_l`, so every mark of `A` appears twice in `A_p`, each time
with weight `1/(1+p)` ([H16](1), (2)). -/
theorem krausOf_mixA2_inr_of_isMark {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) {l : LC.Lab2 k} (hl : l.isMark = true) :
    TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inr l) =
      (((Real.sqrt (1 + p))⁻¹ : ℝ) : ℂ) • TC.krausOf (LC.boxA2 S p τ H Y θ) l := by
  rw [LC.mixA2, TC.EnvBox.krausOf_iso, LC.mixBoxA, TC.EnvBox.kraus_mix_inr]
  change (Real.sqrt (p / (1 + p)) : ℂ) • TC.krausOf (LC.markBoxA' S τ H Y θ) l = _
  rw [krausOf_boxA2_of_isMark S p τ H Y θ hl, smul_smul, Real.sqrt_div hp, div_eq_inv_mul,
    Complex.ofReal_mul]

/-- **[H16](1)**: `A_p = (A + pA')/(1+p) = (A_ord + 2 A_mark)/(1+p)` as completely positive maps
(the left side is `(A + pA')/(1+p)` by `LC.channel_mixA2`). -/
theorem mix_as_channel {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p τ H Y θ)) =
      ((1 + p : ℝ) : ℂ)⁻¹ • (ordChannel S p τ H Y θ + (2 : ℂ) • markChannel S p τ H Y θ) := by
  have hmark : (p : ℂ) • MatrixMap.ofKraus (markKraus (TC.krausOf (LC.markBoxA' S τ H Y θ))) =
      markChannel S p τ H Y θ := by
    apply LinearMap.ext
    intro ρ
    rw [LinearMap.smul_apply, markChannel, TC.ofKraus_apply, TC.ofKraus_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.isMark = true
    · simp only [markKraus, if_pos hl, krausOf_boxA2_of_isMark S p τ H Y θ hl,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsq : star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]
      rw [hsq]
    · simp [markKraus, hl]
  rw [LC.channel_mixA2 S hp τ H Y θ,
    ← ofKraus_ordKraus_add_markKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)),
    ← ofKraus_ordKraus_add_markKraus (TC.krausOf (LC.markBoxA' S τ H Y θ))]
  have hc1 : ((1 / (1 + p) : ℝ) : ℂ) = ((1 + p : ℝ) : ℂ)⁻¹ := by
    push_cast
    exact one_div _
  have hc2 : ((p / (1 + p) : ℝ) : ℂ) = ((1 + p : ℝ) : ℂ)⁻¹ * (p : ℂ) := by
    push_cast
    rw [div_eq_inv_mul]
  rw [hc1, hc2, mul_smul, smul_add (p : ℂ), hmark, ordChannel, markChannel]
  simp only [smul_add, two_smul]
  abel

end Mixture

/-! ### Reweighting the histories by their marks ([H16](2)) -/

section Reweight

variable {k D : ℕ} (S : TC.Sectors k D)

namespace LAppMarkCountAAux

private theorem outRefOp_mulVec_apply {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R]
    [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (O : CMatrix (Out × R)) (v : LC.OmegaOut P R LA LB → ℂ) (o : Out) (z : P.Junk) (r : R)
    (κ : TC.Env P.L (LA ⊕ LB)) :
    (LC.outRefOp P LA LB O *ᵥ v) ((o, z), r, κ) =
      ∑ o' : Out, ∑ r' : R, O (o, r) (o', r') * v ((o', z), r', κ) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single κ]
    · simp [LC.outRefOp_apply]
    · intro κ' _ hκ'
      simp [LC.outRefOp_apply, Ne.symm hκ']
    · intro h
      exact (h (Finset.mem_univ κ)).elim
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [LC.outRefOp_apply, Ne.symm hz']
  · intro h
    exact (h (Finset.mem_univ z)).elim

private theorem sum_env_filled {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (g : TC.Env L α → ℝ) (hg : ∀ κ, (∃ j : Fin L, κ j = none) → g κ = 0) :
    ∑ κ : TC.Env L α, g κ = ∑ e : Fin L → α, g (fun j => some (e j)) := by
  have hinj : Function.Injective (fun (e : Fin L → α) (j : Fin L) => some (e j)) := by
    intro e₁ e₂ h
    funext j
    exact Option.some.inj (congr_fun h j)
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (fun e₁ _ e₂ _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ => hg κ ?_).symm
  by_contra h
  push Not at h
  have hmem : κ ∈ Finset.univ.image (fun (e : Fin L → α) (j : Fin L) => some (e j)) := by
    refine Finset.mem_image.2 ⟨fun j => (κ j).get (Option.isSome_iff_ne_none.2 (h j)),
      Finset.mem_univ _, ?_⟩
    funext j
    exact Option.some_get _
  exact hκ hmem

private theorem sum_omega_filled {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R]
    [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (f : LC.OmegaOut P R LA LB → ℝ)
    (hf : ∀ ω : LC.OmegaOut P R LA LB, (∃ j : Fin P.L, ω.2.2 j = none) → f ω = 0) :
    ∑ ω : LC.OmegaOut P R LA LB, f ω =
      ∑ e : Fin P.L → LA ⊕ LB, ∑ oz : Out × P.Junk, ∑ r : R, f (oz, r, fun j => some (e j)) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  conv_lhs =>
    arg 2; ext κ
    rw [Finset.sum_comm]
  exact sum_env_filled (fun κ => ∑ oz : Out × P.Junk, ∑ r : R, f (oz, r, κ)) fun κ hκ =>
    Finset.sum_eq_zero fun oz _ => Finset.sum_eq_zero fun r _ => hf (oz, r, κ) hκ

private theorem prefixOp_eq_zero_of_slotKraus_eq_zero {D : ℕ} {In Out : Type} [Fintype In]
    [DecidableEq In] [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D)) (e : Fin P.L → I ⊕ J)
    {j : Fin P.L} (hj : P.slotKraus A B j (e j) = 0) :
    ∀ t : ℕ, j.val < t → P.prefixOp A B e t = 0 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hlt : t < P.L
    · rw [TC.Protocol.prefixOp_succ P A B e hlt]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 ht) with rfl | hjt
      · have heq : (⟨j.val, hlt⟩ : Fin P.L) = j := rfl
        rw [heq, TC.Protocol.stepOp, hj, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
      · rw [ih hjt, Matrix.mul_zero]
    · rw [TC.Protocol.prefixOp_succ_of_le P A B e (not_lt.1 hlt)]
      exact ih (by have := j.isLt; omega)

private def liftLabel {k : ℕ} (b : Bool) :
    LC.Lab2 k ⊕ LC.Lab2 k → (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k
  | Sum.inl l => Sum.inl (if b && l.isMark then Sum.inr l else Sum.inl l)
  | Sum.inr r => Sum.inr r

private def unliftLabel {k : ℕ} :
    (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k → LC.Lab2 k ⊕ LC.Lab2 k
  | Sum.inl (Sum.inl l) => Sum.inl l
  | Sum.inl (Sum.inr l) => Sum.inl l
  | Sum.inr r => Sum.inr r

private theorem unliftLabel_liftLabel {k : ℕ} (b : Bool) (x : LC.Lab2 k ⊕ LC.Lab2 k) :
    unliftLabel (liftLabel b x) = x := by
  cases x with
  | inl l => by_cases h : b && l.isMark <;> simp [liftLabel, unliftLabel, h]
  | inr r => rfl

private theorem card_validChoice {k L : ℕ} (e : Fin L → LC.Lab2 k ⊕ LC.Lab2 k) :
    (Finset.univ.filter fun b : Fin L → Bool =>
      ∀ j : Fin L, isMarkRegA (some (e j)) = false → b j = false).card =
      2 ^ markNumA (fun j => some (e j)) := by
  let S : Finset (Fin L → Bool) := Finset.univ.filter fun b =>
    ∀ j : Fin L, isMarkRegA (some (e j)) = false → b j = false
  let T : Finset (Fin L) := Finset.univ.filter fun j => isMarkRegA (some (e j)) = true
  have hbij : S.card = Fintype.card (T → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (b : Fin L → Bool) _ => fun j : T => b j.1) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ h
      have h₁ := (Finset.mem_filter.1 hb₁).2
      have h₂ := (Finset.mem_filter.1 hb₂).2
      funext j
      by_cases hj : isMarkRegA (some (e j)) = true
      · exact congr_fun h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      · have hjf : isMarkRegA (some (e j)) = false := Bool.eq_false_iff.2 hj
        rw [h₁ j hjf, h₂ j hjf]
    · intro f _
      refine ⟨fun j => if hj : j ∈ T then f ⟨j, hj⟩ else false, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hjf => ?_⟩
        have hnot : j ∉ T := by simp [T, hjf]
        simp [hnot]
      · funext ⟨j, hj⟩
        simp [hj]
  change S.card = 2 ^ T.card
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end LAppMarkCountAAux

/-- **[H16](2), the mark reweighting**: replacing `A` by `A_p = (A + pA')/(1+p)` gives every
history with `K` marks at least `2^K (1+p)^{-#A}` times its weight, after any operator `O` on
output ⊗ reference: `∑_ω 2^{K(ω)} |(O v_A)(ω)|² ≤ (1+p)^{#A} ∑_ω' |(O v_{A_p})(ω')|²`, for every
protocol, every input `ψ` and `p ≥ 0` (`#A = P.countA`). -/
theorem mark_reweight {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) (ψ : In × R → ℂ)
    (O : CMatrix (Out × R)) :
    ∑ ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k), (2 : ℝ) ^ markNumA ω.2.2 *
        ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O *ᵥ
          LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) ψ) ω‖ ^ 2 ≤
      (1 + p) ^ P.countA * ∑ ω : LC.OmegaOut P R (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k),
        ‖(LC.outRefOp P (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k) O *ᵥ
          LC.final P (LC.mixA2 S p τ H Y θ) (LC.boxB2 S θ) ψ) ω‖ ^ 2 := by
  let VA := LC.boxA2 S p τ H Y θ
  let VB := LC.boxB2 S θ
  let Vmix := LC.mixA2 S p τ H Y θ
  let A := TC.krausOf VA
  let B := TC.krausOf VB
  let Amix := TC.krausOf Vmix
  let c : ℂ := (((Real.sqrt (1 + p))⁻¹ : ℝ) : ℂ)
  let goodPath (e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) : Prop :=
    ∀ j : Fin P.L, (P.pattern j = false → ∃ l, e j = Sum.inl l) ∧
      (P.pattern j = true → ∃ l, e j = Sum.inr l)
  let validChoice (e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) (b : Fin P.L → Bool) : Prop :=
    ∀ j : Fin P.L, isMarkRegA (some (e j)) = false → b j = false
  let liftPath (e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) (b : Fin P.L → Bool) :
      Fin P.L → (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k :=
    fun j => LAppMarkCountAAux.liftLabel (b j) (e j)
  let F (e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) : ℝ :=
    ∑ oz : Out × P.Junk, ∑ r : R,
      ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O *ᵥ LC.final P VA VB ψ)
        (oz, r, fun j => some (e j))‖ ^ 2
  let G (e' : Fin P.L → (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k) : ℝ :=
    ∑ oz : Out × P.Junk, ∑ r : R,
      ‖(LC.outRefOp P (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k) O *ᵥ LC.final P Vmix VB ψ)
        (oz, r, fun j => some (e' j))‖ ^ 2
  -- Restrict both sums to filled environments
  have hL : ∑ ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k), (2 : ℝ) ^ markNumA ω.2.2 *
      ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) O *ᵥ LC.final P VA VB ψ) ω‖ ^ 2 =
      ∑ e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k, (2 : ℝ) ^ markNumA (fun j => some (e j)) * F e := by
    rw [LAppMarkCountAAux.sum_omega_filled P _ fun ⟨⟨o, z⟩, r, κ⟩ ⟨j, hj⟩ => by
      have hj' : κ j = none := hj
      rw [LAppMarkCountAAux.outRefOp_mulVec_apply]
      have hz : ∑ o' : Out, ∑ r' : R,
          O (o, r) (o', r') * LC.final P VA VB ψ ((o', z), r', κ) = 0 :=
        Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun r' _ => by
          rw [LC.final_apply_of_eq_none P VA VB ψ hj', mul_zero]
      simp [hz]]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F, Finset.mul_sum]
  have hR : ∑ ω : LC.OmegaOut P R (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k),
      ‖(LC.outRefOp P (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k) O *ᵥ LC.final P Vmix VB ψ) ω‖ ^ 2 =
      ∑ e' : Fin P.L → (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k, G e' :=
    LAppMarkCountAAux.sum_omega_filled P _ fun ⟨⟨o, z⟩, r, κ⟩ ⟨j, hj⟩ => by
      have hj' : κ j = none := hj
      rw [LAppMarkCountAAux.outRefOp_mulVec_apply]
      have hz : ∑ o' : Out, ∑ r' : R,
          O (o, r) (o', r') * LC.final P Vmix VB ψ ((o', z), r', κ) = 0 :=
        Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun r' _ => by
          rw [LC.final_apply_of_eq_none P Vmix VB ψ hj', mul_zero]
      simp [hz]
  -- Non-good paths vanish
  have hFzero : ∀ e, ¬ goodPath e → F e = 0 := by
    intro e he
    have hex : ∃ j : Fin P.L, P.slotKraus A B j (e j) = 0 := by
      by_contra h
      push Not at h
      refine he fun j => ⟨fun hj => ?_, fun hj => ?_⟩
      · cases hej : e j with
        | inl l => exact ⟨l, rfl⟩
        | inr r =>
          exfalso
          exact h j (by simp [TC.Protocol.slotKraus, hj, hej])
      · cases hej : e j with
        | inl l =>
          exfalso
          exact h j (by simp [TC.Protocol.slotKraus, hj, hej])
        | inr r => exact ⟨r, rfl⟩
    obtain ⟨j, hj⟩ := hex
    have hpath : P.pathOp A B e = 0 :=
      LAppMarkCountAAux.prefixOp_eq_zero_of_slotKraus_eq_zero P A B e hj P.L j.isLt
    refine Finset.sum_eq_zero fun ⟨o, z⟩ _ => Finset.sum_eq_zero fun r _ => ?_
    rw [LAppMarkCountAAux.outRefOp_mulVec_apply]
    have hz : ∑ o' : Out, ∑ r' : R,
        O (o, r) (o', r') * LC.final P VA VB ψ ((o', z), r', fun j => some (e j)) = 0 :=
      Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun r' _ => by
        rw [LC.final_apply_some, TC.Protocol.kraus, hpath, Matrix.mul_zero, Matrix.zero_mul]
        simp
    simp [hz]
  -- Scaling of prefixOp, pathOp, kraus, and G on lifted good paths
  have h1p : 0 < 1 + p := by linarith
  have hc_norm : ‖c ^ P.countA‖ ^ 2 = ((1 + p) ^ P.countA)⁻¹ := by
    rw [norm_pow, pow_right_comm]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h1p.le]
  have hGeq : ∀ e b, goodPath e → F e = (1 + p) ^ P.countA * G (liftPath e b) := by
    intro e b hgood
    have hpref : ∀ t : ℕ, P.prefixOp Amix B (liftPath e b) t =
        c ^ (Finset.univ.filter fun j : Fin P.L => j.val < t ∧ P.pattern j = false).card •
          P.prefixOp A B e t := by
      intro t
      induction t with
      | zero =>
        simp
      | succ t ih =>
        by_cases hlt : t < P.L
        · rw [TC.Protocol.prefixOp_succ P Amix B _ hlt, TC.Protocol.prefixOp_succ P A B _ hlt, ih]
          set j : Fin P.L := ⟨t, hlt⟩
          have hcard : (Finset.univ.filter fun i : Fin P.L => i.val < t + 1 ∧ P.pattern i = false) =
              if P.pattern j = false then
                insert j (Finset.univ.filter fun i : Fin P.L => i.val < t ∧ P.pattern i = false)
              else Finset.univ.filter fun i : Fin P.L => i.val < t ∧ P.pattern i = false := by
            ext i
            by_cases hpj : P.pattern j = false
            · simp only [if_pos hpj, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · rintro ⟨hi, hpi⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with heq | hlt'
                · left; exact Fin.ext heq
                · right; exact ⟨hlt', hpi⟩
              · rintro (rfl | ⟨hlt', hpi⟩)
                · exact ⟨Nat.lt_succ_self _, hpj⟩
                · exact ⟨Nat.lt_succ_of_lt hlt', hpi⟩
            · simp only [if_neg hpj, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hi, hpi⟩
                refine ⟨?_, hpi⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with heq | hlt'
                · have hij : i = j := Fin.ext heq
                  exact absurd (hij ▸ hpi) hpj
                · exact hlt'
              · rintro ⟨hlt', hpi⟩
                exact ⟨Nat.lt_succ_of_lt hlt', hpi⟩
          have hnotmem : j ∉ Finset.univ.filter fun i : Fin P.L =>
              i.val < t ∧ P.pattern i = false := by
            simp [j]
          cases hpj : P.pattern j with
          | false =>
            obtain ⟨l, hl⟩ := (hgood j).1 hpj
            have hslot : P.slotKraus Amix B j (liftPath e b j) = c • P.slotKraus A B j (e j) := by
              simp only [TC.Protocol.slotKraus, hpj, liftPath, hl, LAppMarkCountAAux.liftLabel,
                TC.Protocol.boxKraus_false_inl]
              by_cases hbm : (b j && l.isMark) = true
              · have hlm : l.isMark = true := by
                  simp only [Bool.and_eq_true] at hbm
                  exact hbm.2
                rw [if_pos hbm]
                exact krausOf_mixA2_inr_of_isMark S hp τ H Y θ hlm
              · rw [if_neg hbm]
                exact krausOf_mixA2_inl S p τ H Y θ l
            have hstep : P.stepOp Amix B j (liftPath e b j) = c • P.stepOp A B j (e j) := by
              simp only [TC.Protocol.stepOp, hslot, Matrix.smul_kronecker, Matrix.mul_smul]
            rw [hcard, if_pos hpj, Finset.card_insert_of_notMem hnotmem, pow_succ', hstep,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          | true =>
            obtain ⟨r, hr⟩ := (hgood j).2 hpj
            have hslot : P.slotKraus Amix B j (liftPath e b j) = P.slotKraus A B j (e j) := by
              simp [TC.Protocol.slotKraus, hpj, liftPath, hr, LAppMarkCountAAux.liftLabel]
            have hstep : P.stepOp Amix B j (liftPath e b j) = P.stepOp A B j (e j) := by
              simp only [TC.Protocol.stepOp, hslot]
            rw [hcard, if_neg (by rw [hpj]; decide), hstep, Matrix.mul_smul]
        · have hge : P.L ≤ t := not_lt.1 hlt
          have hfilt : (Finset.univ.filter fun i : Fin P.L => i.val < t + 1 ∧ P.pattern i = false) =
              Finset.univ.filter fun i : Fin P.L => i.val < t ∧ P.pattern i = false := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hi : i.val < P.L := i.isLt
            constructor <;> rintro ⟨_, hp'⟩ <;> exact ⟨by omega, hp'⟩
          rw [TC.Protocol.prefixOp_succ_of_le P Amix B _ hge,
            TC.Protocol.prefixOp_succ_of_le P A B _ hge, ih, hfilt]
    have hpath : P.pathOp Amix B (liftPath e b) = c ^ P.countA • P.pathOp A B e := by
      have h := hpref P.L
      have hfilt : (Finset.univ.filter fun j : Fin P.L => j.val < P.L ∧ P.pattern j = false) =
          Finset.univ.filter fun j : Fin P.L => P.pattern j = false := by
        ext j; simp
      simpa only [TC.Protocol.pathOp, hfilt, TC.Protocol.countA, TC.Protocol.slots] using h
    have hkraus : ∀ z, P.kraus Amix B (liftPath e b, z) = c ^ P.countA • P.kraus A B (e, z) := by
      intro z
      simp only [TC.Protocol.kraus, hpath, Matrix.mul_smul, Matrix.smul_mul]
    have hfin : ∀ o' z r', LC.final P Vmix VB ψ ((o', z), r', fun j => some (liftPath e b j)) =
        c ^ P.countA * LC.final P VA VB ψ ((o', z), r', fun j => some (e j)) := by
      intro o' z r'
      rw [LC.final_apply_some, LC.final_apply_some, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hkraus z, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    have hGval : G (liftPath e b) = ((1 + p) ^ P.countA)⁻¹ * F e := by
      simp only [G, F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨o, z⟩ _ => Finset.sum_congr rfl fun r _ => ?_
      rw [LAppMarkCountAAux.outRefOp_mulVec_apply, LAppMarkCountAAux.outRefOp_mulVec_apply]
      have hsum : ∑ o' : Out, ∑ r' : R,
          O (o, r) (o', r') * LC.final P Vmix VB ψ ((o', z), r', fun j => some (liftPath e b j)) =
          c ^ P.countA * ∑ o' : Out, ∑ r' : R,
            O (o, r) (o', r') * LC.final P VA VB ψ ((o', z), r', fun j => some (e j)) := by
        simp_rw [hfin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun r' _ => by ring
      rw [hsum, norm_mul, mul_pow, hc_norm]
    rw [hGval, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero P.countA h1p.ne'), one_mul]
  -- Assemble via the injective lift map `(e, b) ↦ liftPath e b`
  let dom : Finset ((Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) × (Fin P.L → Bool)) :=
    Finset.univ.filter fun eb => goodPath eb.1 ∧ validChoice eb.1 eb.2
  have hinj : Set.InjOn (fun eb : (Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k) × (Fin P.L → Bool) =>
      liftPath eb.1 eb.2) (dom : Set _) := by
    intro ⟨e₁, b₁⟩ h₁ ⟨e₂, b₂⟩ h₂ heq
    have he : e₁ = e₂ := by
      funext j
      have h := congrArg LAppMarkCountAAux.unliftLabel (congr_fun heq j)
      simpa only [liftPath, LAppMarkCountAAux.unliftLabel_liftLabel] using h
    subst he
    have hv₁ := (Finset.mem_filter.1 h₁).2.2
    have hv₂ := (Finset.mem_filter.1 h₂).2.2
    refine Prod.ext rfl ?_
    funext j
    have hj := congr_fun heq j
    cases hmf : isMarkRegA (some (e₁ j)) with
    | false => rw [hv₁ j hmf, hv₂ j hmf]
    | true =>
      cases hej : e₁ j with
      | inr r => simp [hej, isMarkRegA] at hmf
      | inl l =>
        have hlm : l.isMark = true := by simpa [hej, isMarkRegA] using hmf
        simp only [liftPath, hej, LAppMarkCountAAux.liftLabel, hlm, Bool.and_true] at hj
        cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
        · exact hb₁.trans hb₂.symm
        · simp [hb₁, hb₂] at hj
        · simp [hb₁, hb₂] at hj
        · exact hb₁.trans hb₂.symm
  rw [hL, hR]
  have hLHS : ∑ e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k,
      (2 : ℝ) ^ markNumA (fun j => some (e j)) * F e =
      ∑ eb ∈ dom, (1 + p) ^ P.countA * G (liftPath eb.1 eb.2) := by
    calc ∑ e : Fin P.L → LC.Lab2 k ⊕ LC.Lab2 k, (2 : ℝ) ^ markNumA (fun j => some (e j)) * F e
        = ∑ e ∈ Finset.univ.filter goodPath,
            (2 : ℝ) ^ markNumA (fun j => some (e j)) * F e := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_).symm
          have hng : ¬ goodPath e := by simpa using he
          rw [hFzero e hng, mul_zero]
      _ = ∑ e ∈ Finset.univ.filter goodPath,
            ∑ b ∈ Finset.univ.filter (validChoice e),
              (1 + p) ^ P.countA * G (liftPath e b) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hg : goodPath e := (Finset.mem_filter.1 he).2
          rw [Finset.sum_congr rfl fun b _ => (hGeq e b hg).symm, Finset.sum_const, nsmul_eq_mul,
            LAppMarkCountAAux.card_validChoice e, Nat.cast_pow, Nat.cast_ofNat]
      _ = ∑ eb ∈ dom, (1 + p) ^ P.countA * G (liftPath eb.1 eb.2) := by
          simp only [dom, Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hg : goodPath e <;> simp [hg]
  rw [hLHS, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p.le _)
  calc ∑ eb ∈ dom, G (liftPath eb.1 eb.2)
      = ∑ e' ∈ dom.image (fun eb => liftPath eb.1 eb.2), G e' :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ e' : Fin P.L → (LC.Lab2 k ⊕ LC.Lab2 k) ⊕ LC.Lab2 k, G e' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e' _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Reweight

end

end Indefinite.LApp
