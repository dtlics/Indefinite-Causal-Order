import Indefinite.LAppSymSectors
import Indefinite.LCHistory

/-!
# Fresh halves of the boxes and the fresh marginal `[L7]` (`LAppExceptionalA`)

First part of the Tier C module `LAppExceptional` (row `LAppExceptional` of
Tier C outline, Part 5.7, the Lemma 9 chain), split off for length.  Consumers import
`LAppExceptional`, which imports this file.  Here: the effect of a label test (`labelEffect`),
the two freshness hypotheses on a box (`IsFresh`, `EffectLE`), the sites of the slots
(`slotFamily`), the expectation of a test in the purified output (`finalExp`) and the
chronological marginal bounds (`fresh_marginal_le`, `product_marginal_le`).

**Paper.** Appendix C (`locations.tex`), subsection `app:port`, the paragraph before
`eq:rows`: "At each selected call there is a fresh half, regardless of the input.  On any `a`
specified positions, the subnormalized fresh marginal requiring the tags is bounded above by
`(z/n)^a I`, with `z = p` for `C` and `z = 1` for `P`.  To see this, trace the future after the
last selected position.  The new half in the environment is maximally mixed independent of
earlier registers and the tag has effect at most `zI` on the input.  Iterate."  The paragraph
before `eq:jointrow`: "Any fixed rank-one test on this pair has conditional probability at most
`1/n` because one leg is fresh. ... test in chronological order."

**Plan.** lower-bound appendix outline: `[L7]` (claim in Part 1, proof notes in Part 2), `[L9]`
steps (2)–(3), §5.3 entry `LAppExceptional` (`fresh_marginal_le`), flag FL11 ("sites with the
wrong tag contribute zero").  Tier C outline: Part 5.7 (row `LAppExceptional`).

## Names (plan → Lean)

| plan | here |
|---|---|
| `a` selected slots of one box, with the required tags | `S : Finset (Fin P.L)` and a label field `g s` per slot (absent off the tag) |
| the list as sites | `slotFamily R g hg : SiteFamily (R × TC.Env P.L (LA ⊕ LB)) (Fin P.L) W` |
| "fresh half maximally mixed, the tag has effect at most `zI`" | `IsFresh K f (z / n)` |
| "a fixed rank-one test has conditional probability at most `1/n`" | `EffectLE K f (1 / n)` |
| `𝔼 ⟪X⟫` before restricting to the output | `finalExp P VA VB ψ X` |
| `tagMarginal S ≤ (z / n) ^ a • 1` | `fresh_marginal_le` (tested against every `Y ⪰ 0`) |
| chronological testing of tensor powers (`[L9]`(3)) | `product_marginal_le` |

## Conventions

* A box is a Kraus family `K : Lab → CMatrix (Fin D)`.  At slot `s` the purified model
  (`LC.slotOp`) uses the padded family `P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s` on the
  labels `LA ⊕ LB`.
* `labelEffect K Q = Σ_{l,l'} Q l l' K_lᴴ K_{l'}` is the operator on the input whose
  expectation is the expectation of the label test `Q` after one call; for a Stinespring
  isometry it is `Vᴴ (1 ⊗ Q) V` (`labelEffect_krausOf`).
* A list is a label field `g s : TC.Lens (LA ⊕ LB) W` per slot: for example the fresh index `a`
  of the return labels `C:(u, a)` of box `A`, as `fA.sum TC.Lens.empty`.  The field is absent on
  the labels with the wrong tag and on blank registers; such sites contribute zero (the zero
  convention of `TC.Lens.op`).  Site `s` of `slotFamily R g hg` is the field `g s` of
  environment register `s`.
* `IsFresh K f w`: the effect of every test `E` on the field is `Tr E • M` for one `M ⪯ w I`
  (trace form: the field is maximally mixed and decoupled, weighted by its tag).
  `EffectLE K f w`: every `Y ⪰ 0` has effect `⪯ w Tr Y • I` (positivity only).  `IsFresh`
  implies `EffectLE` (`IsFresh.effectLE`).  The fresh fields `v` of `P:(j, v)` and `a` of
  `C:(u, a)` of the boxes of `LCFamily1` have trace-form effects
  (`M = (1 - η) r n⁻¹ Π_0` and `M = (1 - η) r p n⁻¹ Π_1`), the joint field `(j, v)` only an
  `EffectLE` bound (`Π_0 ⊗ Tr_v Y / n`).
* Loewner order of `MatrixOrder` with complex scalars, as in `LAppSymSectors`.
* All bounds hold for every pair of isometric boxes and are multiplied by
  `‖ψ‖² = Σ_x ‖ψ x‖ ^ 2`; averages over hidden parameters are taken by the consumers.

## Why two freshness hypotheses

`EffectLE` alone does not give `fresh_marginal_le` (only `product_marginal_le`): a box that
writes a coherent copy of its input into the field with amplitude `√w` has effect `w E ⪯ w Tr E`,
but if the partner of an earlier fresh half is sent into it, the two fields carry `w Φ` with
`Φ` maximally entangled, of norm `w`, not `w / n`.  The trace form excludes this.  For the joint
list `(I, O)` of `eq:jointrow` only `EffectLE` holds (the input leg `I` may be correlated with
earlier fresh halves); this is why `[L9]` tests tensor powers and resolves the symmetrizer by
the Haar integral (`LAppExceptional`).

## Main statements

* `labelEffect_krausOf`; the slot bridges `labelEffect_slotKraus_of_false`,
  `labelEffect_slotKraus_of_true`, `IsFresh.slot_of_false`, `IsFresh.slot_of_true`,
  `EffectLE.slot_of_false`, `EffectLE.slot_of_true` (a field `fA.sum fB` at a slot of box `A`
  sees only `VA`); `IsFresh.effectLE`, `IsFresh.labelEffect_op_one_le` (the tag has effect at
  most `zI`).
* `finalExp` with `finalExp_add`, `finalExp_sum`, `finalExp_smul`, `finalExp_mono`,
  `finalExp_nonneg`, `finalExp_one`, `finalExp_one_sub_mul_le` (union bound for commuting
  projections).
* `fresh_marginal_le` (`[L7]`): slots `S` with `IsFresh` of weight `w ≥ 0`, `Y ⪰ 0` on the joint
  field of `S`: `finalExp (op Y) ≤ w ^ |S| · Re Tr Y · ‖ψ‖²`.
* `product_marginal_le` (`[L9]`(3)): slots `S` with `EffectLE` of weight `w ≥ 0`, tensor
  products `⊗_{s ∈ S} Y s` of `Y s ⪰ 0`: `finalExp ≤ w ^ |S| · Π_s Re Tr (Y s) · ‖ψ‖²`.

## Proof routes

* `labelEffect_krausOf`: entrywise, `Matrix.mul_apply`, `kroneckerMap_apply`,
  `Fintype.sum_prod_type`, `Finset.sum_comm`.
* `labelEffect_slotKraus_of_false/true`: `TC.Protocol.slotKraus`, `hs`, `Fintype.sum_sum_type`;
  the terms with a label of the other box vanish (`boxKraus_*_inr`, `boxKraus_*_inl`), and
  `(fA.sum fB).op E (inl l) (inl l') = fA.op E l l'` (`TC.Lens.op_apply`, `TC.Lens.link`).
* `IsFresh.effectLE`: `E.trace = (E.trace.re : ℂ)` for `E ⪰ 0`; `Tr E • M ⪯ Tr E • w I` by
  scaling the Loewner inequality with a nonnegative real.
* `finalExp_*`: `LC.lift_add`, `LC.lift_smul`, `LC.lift_one`, `LC.final_norm`; for
  `finalExp_mono`, `lift (Y - X) = 1 ⊗ (Y - X) ⪰ 0` (`PosSemidef.kronecker`-type lemma, or
  entrywise as a sum of quadratic forms over `Out × Junk`); for the union bound,
  `(1 - G)(1 - G') ⪰ 0` is a projection.
* `fresh_marginal_le`: strong induction on `S.card`.  `S = ∅`: `lensOn ∅` is present everywhere,
  `op Y = Y () () • 1`, `finalExp_one`.  Otherwise let `s = S.max'`.  The test is supported before
  `s + 1` (`LC.SuppLT`), so `LC.cancel_backwards_final` with `τ = s + 1` moves it to the history
  at `s + 1 = midOp ∘ slotOp s` of the history at `s` (`LC.history_succ`,
  `LC.midOp_mul_liftRun`).  Expand `Y` along the site `s`
  (`Y = Σ_{w,w'} E_{ww'} ⊗ Y_{ww'}` through `lensOn S ≅ pair (lens s) (lensOn (S.erase s))`);
  `LC.slotOp_mulVec_apply` turns the test `E_{ww'}` on register `s` into `labelEffect K (g s).op
  E_{ww'} = Tr E_{ww'} • M` on the data, so the expectation is `⟨h, (M ⊗ Tr_s Y) h⟩` with the
  partial trace `Tr_s Y ⪰ 0` on the joint field of `S.erase s`; `M ⪯ w I` on the data factor and
  `Tr_s Y ⪰ 0` on the environment factor give `≤ w ⟨h, (1 ⊗ Tr_s Y) h⟩`, and
  `cancel_backwards_final` with `τ = s` returns to the output; `Tr (Tr_s Y) = Tr Y`.
* `product_marginal_le`: the same induction with `Y = Y s ⊗ (⊗_{S.erase s} Y)`; here
  `labelEffect K ((g s).op (Y s)) ⪯ w Tr (Y s) I` (`EffectLE`) and the product of the other
  factors is `⪰ 0` (`piKron` of positive matrices).
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppExceptionalAAux

/-! #### Positivity helpers -/

theorem posSemidef_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : CMatrix α} {B : CMatrix β} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have heq : (star X * X) ⊗ₖ (star Y * Y) = (X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rfl
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem lens_op_posSemidef {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens α V} (hℓ : ℓ.Lawful) {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    (ℓ.op A).PosSemidef := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change (ℓ.op (Xᴴ * X)).PosSemidef
  rw [TC.Lens.op_mul hℓ, ← TC.Lens.op_conjTranspose hℓ]
  exact Matrix.posSemidef_conjTranspose_mul_self _


theorem trace_eq_ofReal_re_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : CMatrix α} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) ∧ 0 ≤ A.trace.re := by
  have h0 : (0 : ℂ) ≤ A.trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ => ?_
    have hi := hA.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  exact ⟨Complex.ext rfl (by simp [him]), hre⟩

/-! #### Lens helpers -/

theorem link_sum_inl {α β V : Type*} [DecidableEq α] [DecidableEq β]
    (fA : TC.Lens α V) (fB : TC.Lens β V) (a a' : α) :
    (fA.sum fB).link (Sum.inl a) (Sum.inl a') = fA.link a a' := by
  cases h1 : fA.get a with
  | none =>
    rw [TC.Lens.link_of_get_left_eq_none (show (fA.sum fB).get (Sum.inl a) = none from h1),
      TC.Lens.link_of_get_left_eq_none h1]
  | some v =>
    cases h2 : fA.get a' with
    | none =>
      rw [TC.Lens.link_of_get_right_eq_none (show (fA.sum fB).get (Sum.inl a') = none from h2),
        TC.Lens.link_of_get_right_eq_none h2]
    | some v' =>
      rw [TC.Lens.link_of_get (show (fA.sum fB).get (Sum.inl a) = some v from h1)
            (show (fA.sum fB).get (Sum.inl a') = some v' from h2),
          TC.Lens.link_of_get h1 h2]
      simp [TC.Lens.sum]

theorem link_sum_inr {α β V : Type*} [DecidableEq α] [DecidableEq β]
    (fA : TC.Lens α V) (fB : TC.Lens β V) (b b' : β) :
    (fA.sum fB).link (Sum.inr b) (Sum.inr b') = fB.link b b' := by
  cases h1 : fB.get b with
  | none =>
    rw [TC.Lens.link_of_get_left_eq_none (show (fA.sum fB).get (Sum.inr b) = none from h1),
      TC.Lens.link_of_get_left_eq_none h1]
  | some v =>
    cases h2 : fB.get b' with
    | none =>
      rw [TC.Lens.link_of_get_right_eq_none (show (fA.sum fB).get (Sum.inr b') = none from h2),
        TC.Lens.link_of_get_right_eq_none h2]
    | some v' =>
      rw [TC.Lens.link_of_get (show (fA.sum fB).get (Sum.inr b) = some v from h1)
            (show (fA.sum fB).get (Sum.inr b') = some v' from h2),
          TC.Lens.link_of_get h1 h2]
      simp [TC.Lens.sum]

theorem option_op_eq_whole_op {α V : Type*} [DecidableEq α] [DecidableEq V]
    (f : TC.Lens α V) (E : Matrix V V ℂ) :
    f.option.op E = (TC.Lens.whole : TC.Lens α α).option.op (f.op E) := by
  ext o o'
  cases o with
  | none =>
    simp [TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none (show f.option.get none = none from rfl),
      TC.Lens.link_of_get_left_eq_none
        (show (TC.Lens.whole : TC.Lens α α).option.get none = none from rfl)]
  | some l =>
    cases o' with
    | none =>
      simp [TC.Lens.op_apply,
        TC.Lens.link_of_get_right_eq_none (show f.option.get none = none from rfl),
        TC.Lens.link_of_get_right_eq_none
          (show (TC.Lens.whole : TC.Lens α α).option.get none = none from rfl)]
    | some l' =>
      have hl2 : (TC.Lens.whole : TC.Lens α α).option.link (some l) (some l') = some (l, l') := by
        rw [TC.Lens.link_of_get (v := l) (v' := l') rfl rfl]
        simp [TC.Lens.option, TC.Lens.whole]
      rw [TC.Lens.op_apply, TC.Lens.op_apply, hl2, Option.elim_some, TC.Lens.op_apply]
      cases h1 : f.get l with
      | none =>
        rw [TC.Lens.link_of_get_left_eq_none (show f.option.get (some l) = none from h1),
          TC.Lens.link_of_get_left_eq_none h1]
      | some v =>
        cases h2 : f.get l' with
        | none =>
          rw [TC.Lens.link_of_get_right_eq_none (show f.option.get (some l') = none from h2),
            TC.Lens.link_of_get_right_eq_none h2]
        | some v' =>
          rw [TC.Lens.link_of_get (show f.option.get (some l) = some v from h1)
                (show f.option.get (some l') = some v' from h2),
              TC.Lens.link_of_get h1 h2]
          simp [TC.Lens.option]

private theorem op_eq_op_submatrix {α V₁ V₂ : Type*} [DecidableEq α] {ℓ₁ : TC.Lens α V₁}
    {ℓ₂ : TC.Lens α V₂} (e : V₁ ≃ V₂) (hget : ∀ a, ℓ₂.get a = (ℓ₁.get a).map e)
    (hset : ∀ a x, ℓ₂.set a (e x) = ℓ₁.set a x) (B : Matrix V₂ V₂ ℂ) :
    ℓ₂.op B = ℓ₁.op (B.submatrix e e) := by
  have hl : ∀ a a', ℓ₂.link a a' = (ℓ₁.link a a').map (Prod.map e e) := by
    intro a a'
    cases h1 : ℓ₁.get a with
    | none =>
      have h1' : ℓ₂.get a = none := by rw [hget, h1, Option.map_none]
      rw [TC.Lens.link_of_get_left_eq_none h1, TC.Lens.link_of_get_left_eq_none h1',
        Option.map_none]
    | some x =>
      cases h2 : ℓ₁.get a' with
      | none =>
        have h2' : ℓ₂.get a' = none := by rw [hget, h2, Option.map_none]
        rw [TC.Lens.link_of_get_right_eq_none h2, TC.Lens.link_of_get_right_eq_none h2',
          Option.map_none]
      | some x' =>
        have h1' : ℓ₂.get a = some (e x) := by rw [hget, h1, Option.map_some]
        have h2' : ℓ₂.get a' = some (e x') := by rw [hget, h2, Option.map_some]
        rw [TC.Lens.link_of_get h1 h2, TC.Lens.link_of_get h1' h2', hset]
        by_cases hs : ℓ₁.set a x' = a'
        · rw [if_pos hs, if_pos hs, Option.map_some, Prod.map_apply]
        · rw [if_neg hs, if_neg hs, Option.map_none]
  ext a a'
  rw [TC.Lens.op_apply, TC.Lens.op_apply, hl]
  cases ℓ₁.link a a' with
  | none => rfl
  | some p => rfl

/-- Insert a value at `s ∈ S` into a function on `S.erase s`. -/
def insertFn {ι W : Type*} [DecidableEq ι] {S : Finset ι} (s : ι)
    (v : W) (f : S.erase s → W) : S → W :=
  fun t => if h : t.1 = s then v else f ⟨t.1, Finset.mem_erase.mpr ⟨h, t.2⟩⟩

/-- Equivalence `W × (S.erase s → W) ≃ (S → W)` for `s ∈ S`. -/
def insertEquiv {ι W : Type*} [DecidableEq ι] {S : Finset ι} {s : ι} (hs : s ∈ S) :
    (W × (S.erase s → W)) ≃ (S → W) where
  toFun p := insertFn s p.1 p.2
  invFun h := (h ⟨s, hs⟩, fun t => h ⟨t.1, Finset.mem_of_mem_erase t.2⟩)
  left_inv p := by
    obtain ⟨v, f⟩ := p
    refine Prod.ext (by simp [insertFn]) (funext fun ⟨t, ht⟩ => ?_)
    simp [insertFn, Finset.ne_of_mem_erase ht]
  right_inv h := funext fun ⟨t, ht⟩ => by
    by_cases hts : t = s
    · subst hts; simp [insertFn]
    · simp [insertFn, hts]

private theorem foldWrite_perm_aux {Ω ι V : Type*} (F : SiteFamily Ω ι V)
    {l₁ l₂ : List (ι × V)} (hp : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) (ω : Ω) :
    l₁.foldr (fun p ω' => (F.lens p.1).set ω' p.2) ω =
      l₂.foldr (fun p ω' => (F.lens p.1).set ω' p.2) ω := by
  induction hp generalizing ω with
  | nil => rfl
  | cons p _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact congrArg (fun ω' => (F.lens p.1).set ω' p.2) (ih hnd.2 ω)
  | swap q p t =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    exact (F.indep p.1 q.1 hnd.1.1).set_comm _ p.2 q.2
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hnd ω).trans (ih₂ ((hp₁.map Prod.fst).nodup_iff.mp hnd) ω)

theorem lensOn_op_insert {Ω ι W : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    [Fintype W] (F : SiteFamily Ω ι W) {S : Finset ι} {s : ι} (hs : s ∈ S)
    (Y : CMatrix (S → W)) :
    (F.lensOn S).op Y =
      ((F.lens s).pair (F.lensOn (S.erase s))).op
        (Y.submatrix (insertEquiv hs) (insertEquiv hs)) := by
  let S' := S.erase s
  let e := insertEquiv (W := W) hs
  have hget : ∀ ω, (F.lensOn S).get ω = (((F.lens s).pair (F.lensOn S')).get ω).map e := by
    intro ω
    by_cases hp : ∀ i : S, ((F.lens i.1).get ω).isSome
    · have hs_pres : ((F.lens s).get ω).isSome := hp ⟨s, hs⟩
      have hS'_pres : ∀ i : S', ((F.lens i.1).get ω).isSome := fun i =>
        hp ⟨i.1, Finset.mem_of_mem_erase i.2⟩
      have hgS : (F.lensOn S).get ω = some (fun i => ((F.lens i.1).get ω).get (hp i)) := by
        dsimp only [SiteFamily.lensOn]; rw [dif_pos hp]
      have hgS' : (F.lensOn S').get ω = some (fun i => ((F.lens i.1).get ω).get (hS'_pres i)) := by
        dsimp only [SiteFamily.lensOn]; rw [dif_pos hS'_pres]
      have hgs : (F.lens s).get ω = some (((F.lens s).get ω).get hs_pres) :=
        (Option.some_get hs_pres).symm
      have hpair : ((F.lens s).pair (F.lensOn S')).get ω =
          some (((F.lens s).get ω).get hs_pres,
            fun i : S' => ((F.lens i.1).get ω).get (hS'_pres i)) := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs_pres
        change ((F.lens s).get ω).bind (fun v => ((F.lensOn S').get ω).map fun w => (v, w)) = _
        simp only [hv, Option.bind_some, hgS', Option.map_some, Option.get_some]
      rw [hgS, hpair, Option.map_some, Option.some.injEq]
      funext ⟨t, ht⟩
      by_cases hts : t = s
      · subst hts; simp [e, insertEquiv, insertFn]
      · simp [e, insertEquiv, insertFn, hts]
    · have hnS : (F.lensOn S).get ω = none := by
        dsimp only [SiteFamily.lensOn]; rw [dif_neg hp]
      rw [hnS]
      push Not at hp
      obtain ⟨⟨t, ht⟩, htnone⟩ := hp
      have htn : (F.lens t).get ω = none := Option.not_isSome_iff_eq_none.mp htnone
      by_cases hts : t = s
      · subst hts
        change none = Option.map _ (((F.lens t).get ω).bind _)
        rw [htn]; rfl
      · have hnS' : (F.lensOn S').get ω = none :=
          F.lensOn_get_eq_none_iff.mpr ⟨t, Finset.mem_erase.mpr ⟨hts, ht⟩, htn⟩
        change none = Option.map _ (((F.lens s).get ω).bind (fun v => ((F.lensOn S').get ω).map _))
        rw [hnS']; cases (F.lens s).get ω <;> rfl
  have hset : ∀ ω p, (F.lensOn S).set ω (e p) =
      ((F.lens s).pair (F.lensOn S')).set ω p := by
    intro ω ⟨v, f⟩
    have hiff : (∀ i : S, ((F.lens i.1).get ω).isSome) ↔
        ((F.lens s).get ω).isSome ∧ ((F.lensOn S').get ω).isSome := by
      constructor
      · intro h
        refine ⟨h ⟨s, hs⟩, ?_⟩
        have hS' : ∀ i : S', ((F.lens i.1).get ω).isSome := fun i =>
          h ⟨i.1, Finset.mem_of_mem_erase i.2⟩
        dsimp only [SiteFamily.lensOn]; rw [dif_pos hS']; rfl
      · rintro ⟨h1, h2⟩ ⟨t, ht⟩
        by_cases hts : t = s
        · subst hts; exact h1
        · by_contra hnt
          have hnS' : (F.lensOn S').get ω = none :=
            F.lensOn_get_eq_none_iff.mpr
              ⟨t, Finset.mem_erase.mpr ⟨hts, ht⟩, Option.not_isSome_iff_eq_none.mp hnt⟩
          rw [hnS'] at h2; exact Bool.false_ne_true h2
    by_cases hp : ∀ i : S, ((F.lens i.1).get ω).isSome
    · have ⟨hs_p, hS'_p⟩ := hiff.mp hp
      have hS'_all : ∀ i : S', ((F.lens i.1).get ω).isSome := fun i =>
        hp ⟨i.1, Finset.mem_of_mem_erase i.2⟩
      have hlhs : (F.lensOn S).set ω (e (v, f)) = F.writeOn S (e (v, f)) ω := by
        dsimp only [SiteFamily.lensOn]; exact if_pos hp
      have hrhs : ((F.lens s).pair (F.lensOn S')).set ω (v, f) =
          (F.lens s).set (F.writeOn S' f ω) v := by
        have h1 : ((F.lens s).pair (F.lensOn S')).set ω (v, f) =
            (F.lens s).set ((F.lensOn S').set ω f) v := by
          dsimp only [TC.Lens.pair]; exact if_pos ⟨hs_p, hS'_p⟩
        have h2 : (F.lensOn S').set ω f = F.writeOn S' f ω := by
          dsimp only [SiteFamily.lensOn]; exact if_pos hS'_all
        rw [h1, h2]
      rw [hlhs, hrhs, SiteFamily.writeOn, SiteFamily.writeOn]
      have hperm : (S.attach.toList.map fun i : S => (i.1, e (v, f) i)).Perm
          ((s, v) :: S'.attach.toList.map fun i : S' => (i.1, f i)) := by
        have hnd1 : (S.attach.toList.map fun i : S => (i.1, e (v, f) i)).Nodup := by
          have : ((S.attach.toList.map fun i : S => (i.1, e (v, f) i)).map Prod.fst).Nodup := by
            rw [List.map_map]
            exact (Finset.nodup_toList S.attach).map Subtype.val_injective
          exact this.of_map Prod.fst
        have hnd2 : ((s, v) :: S'.attach.toList.map fun i : S' => (i.1, f i)).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, ?_⟩
          · intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨⟨t, ht⟩, _, heq⟩ := hmem
            exact (Finset.ne_of_mem_erase ht) (Prod.mk.inj heq).1
          · have : ((S'.attach.toList.map fun i : S' => (i.1, f i)).map Prod.fst).Nodup := by
              rw [List.map_map]
              exact (Finset.nodup_toList S'.attach).map Subtype.val_injective
            exact this.of_map Prod.fst
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun q => ?_
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, List.mem_cons]
        constructor
        · rintro ⟨⟨t, ht⟩, hq⟩
          by_cases hts : t = s
          · left; subst hts; simpa [e, insertEquiv, insertFn] using hq.symm
          · right; refine ⟨⟨t, Finset.mem_erase.mpr ⟨hts, ht⟩⟩, ?_⟩
            simpa [e, insertEquiv, insertFn, hts] using hq
        · rintro (hq | ⟨⟨t, ht⟩, hq⟩)
          · refine ⟨⟨s, hs⟩, ?_⟩
            simpa [e, insertEquiv, insertFn] using hq.symm
          · refine ⟨⟨t, Finset.mem_of_mem_erase ht⟩, ?_⟩
            simpa [e, insertEquiv, insertFn, Finset.ne_of_mem_erase ht] using hq
      have hnd : ((S.attach.toList.map fun i : S => (i.1, e (v, f) i)).map Prod.fst).Nodup := by
        rw [List.map_map]
        exact (Finset.nodup_toList S.attach).map Subtype.val_injective
      calc S.attach.toList.foldr (fun (i : S) ω' => (F.lens i.1).set ω' (e (v, f) i)) ω
          = (S.attach.toList.map fun i : S => (i.1, e (v, f) i)).foldr
              (fun q ω' => (F.lens q.1).set ω' q.2) ω := by rw [List.foldr_map]
        _ = ((s, v) :: S'.attach.toList.map fun i : S' => (i.1, f i)).foldr
              (fun q ω' => (F.lens q.1).set ω' q.2) ω := foldWrite_perm_aux F hperm hnd ω
        _ = (F.lens s).set
              (S'.attach.toList.foldr (fun (i : S') ω' => (F.lens i.1).set ω' (f i)) ω) v := by
            simp [List.foldr_map]
    · have hlhs : (F.lensOn S).set ω (e (v, f)) = ω := by
        dsimp only [SiteFamily.lensOn]; exact if_neg hp
      have hrhs : ((F.lens s).pair (F.lensOn S')).set ω (v, f) = ω := by
        dsimp only [TC.Lens.pair]; exact if_neg (mt hiff.mpr hp)
      rw [hlhs, hrhs]
  exact op_eq_op_submatrix e hget hset Y

/-- Partial trace over site `s` of a matrix on `S → W`. -/
def ptraceAt {ι W : Type*} [DecidableEq ι] [Fintype W] {S : Finset ι} (s : ι)
    (Y : CMatrix (S → W)) : CMatrix (S.erase s → W) :=
  Matrix.of fun f₁ f₂ => ∑ v : W, Y (insertFn s v f₁) (insertFn s v f₂)

theorem ptraceAt_posSemidef {ι W : Type*} [DecidableEq ι] [Fintype ι] [Fintype W] [DecidableEq W]
    {S : Finset ι} (s : ι) {Y : CMatrix (S → W)} (hY : Y.PosSemidef) :
    (ptraceAt s Y).PosSemidef := by
  have heq : ptraceAt s Y = ∑ v : W, Y.submatrix (insertFn s v) (insertFn s v) := by
    ext f₁ f₂; simp [ptraceAt, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun v _ => hY.submatrix _

theorem ptraceAt_trace {ι W : Type*} [DecidableEq ι] [Fintype W] {S : Finset ι} {s : ι}
    (hs : s ∈ S) (Y : CMatrix (S → W)) : (ptraceAt s Y).trace = Y.trace := by
  rw [Matrix.trace, Matrix.trace]
  calc ∑ f : S.erase s → W, ∑ v : W, Y (insertFn s v f) (insertFn s v f)
      = ∑ p : W × (S.erase s → W), Y (insertEquiv hs p) (insertEquiv hs p) := by
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type fun p : W × (S.erase s → W) =>
          Y (insertEquiv hs p) (insertEquiv hs p)).symm
    _ = ∑ h : S → W, Y h h := Fintype.sum_equiv (insertEquiv hs) _ _ fun _ => rfl

/-! #### Support and slot-operator helpers -/

theorem cutEnv_eq_of_lt {L : ℕ} {Lab : Type} {τ : ℕ} {j : Fin L} (hj : (j : ℕ) < τ)
    (κ : TC.Env L Lab) : LC.cutEnv τ κ j = κ j :=
  if_pos hj

theorem cutEnv_update_of_lt {L : ℕ} {Lab : Type} {τ : ℕ} {j : Fin L} (hj : (j : ℕ) < τ)
    (κ : TC.Env L Lab) (v : Option Lab) :
    LC.cutEnv τ (Function.update κ j v) = Function.update (LC.cutEnv τ κ) j v := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [LC.cutEnv_apply, hj]
  · simp [LC.cutEnv_apply, Function.update_of_ne hkj]

end LAppExceptionalAAux

/-! ### Tensor products of finite families of matrices -/

section PiKron

variable {κ W : Type*} [Fintype κ]

/-- The tensor product `⊗_i Y_i` of a finite family of matrices, as a matrix on the words
`κ → W` (for `κ` empty it is the `1 × 1` identity). -/
def piKron (Y : κ → Matrix W W ℂ) : Matrix (κ → W) (κ → W) ℂ :=
  Matrix.of fun x y => ∏ i, Y i (x i) (y i)

theorem piKron_apply (Y : κ → Matrix W W ℂ) (x y : κ → W) :
    piKron Y x y = ∏ i, Y i (x i) (y i) :=
  rfl

end PiKron

/-! ### Effects of label tests and the freshness hypotheses -/

section Effects

variable {D : ℕ} {Lab W : Type*} [Fintype Lab]

/-- **The effect of a label test** `Q` through the Kraus family `K`:
`Σ_{l,l'} Q l l' K_lᴴ K_{l'}`, the operator on the input whose expectation is the expectation of
`Q` on the label written by one call (`= Vᴴ (1 ⊗ Q) V` for the Stinespring isometry `V` of `K`,
`labelEffect_krausOf`). -/
def labelEffect (K : Lab → CMatrix (Fin D)) (Q : Matrix Lab Lab ℂ) : CMatrix (Fin D) :=
  ∑ l, ∑ l', Q l l' • ((K l)ᴴ * K l')

@[simp] theorem labelEffect_zero (K : Lab → CMatrix (Fin D)) :
    labelEffect K (0 : Matrix Lab Lab ℂ) = 0 := by
  simp [labelEffect]

/-- The effect through the Kraus operators of a Stinespring matrix `V` (environment second):
`Vᴴ (1 ⊗ Q) V`. -/
theorem labelEffect_krausOf (V : Matrix (Fin D × Lab) (Fin D) ℂ) (Q : Matrix Lab Lab ℂ) :
    labelEffect (TC.krausOf V) Q = Vᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ Q) * V := by
  ext x y
  simp only [labelEffect, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, TC.krausOf_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, Finset.mul_sum]
  calc ∑ l : Lab, ∑ l' : Lab, ∑ z : Fin D, Q l l' * (star (V (z, l) x) * V (z, l') y)
      = ∑ z : Fin D, ∑ l : Lab, ∑ l' : Lab, Q l l' * (star (V (z, l) x) * V (z, l') y) := by
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ z' : Fin D, ∑ l' : Lab,
          (∑ z : Fin D, ∑ l : Lab, star (V (z, l) x) * ((if z = z' then 1 else 0) * Q l l')) *
            V (z', l') y := by
        have hinner : ∀ (z' : Fin D) (l' : Lab),
            (∑ z : Fin D, ∑ l : Lab, star (V (z, l) x) * ((if z = z' then 1 else 0) * Q l l')) *
              V (z', l') y =
            ∑ l : Lab, Q l l' * (star (V (z', l) x) * V (z', l') y) := by
          intro z' l'
          rw [Finset.sum_eq_single z']
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by simp; ring
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ z') h
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun z' _ => Finset.sum_comm

variable [Fintype W] [DecidableEq Lab]

/-- **A fresh field** `f` of the box `K` with weight `w` (`[L7]`: "the new half in the
environment is maximally mixed independent of earlier registers and the tag has effect at most
`zI` on the input", with `w = z / n`): the effect of every test `E` on the field is `Tr E` times
one operator `M ⪯ w I` on the input. -/
def IsFresh (K : Lab → CMatrix (Fin D)) (f : TC.Lens Lab W) (w : ℝ) : Prop :=
  ∃ M : CMatrix (Fin D), M ≤ (w : ℂ) • (1 : CMatrix (Fin D)) ∧
    ∀ E : Matrix W W ℂ, labelEffect K (f.op E) = E.trace • M

/-- **A field with a fresh leg** (`[L9]`(2): "any fixed rank-one test on this pair has
conditional probability at most `1/n` because one leg is fresh"), with weight `w`: every test
`Y ⪰ 0` on the field has effect at most `w Tr Y` on the input. -/
def EffectLE (K : Lab → CMatrix (Fin D)) (f : TC.Lens Lab W) (w : ℝ) : Prop :=
  ∀ Y : Matrix W W ℂ, Y.PosSemidef →
    labelEffect K (f.op Y) ≤ ((w : ℂ) * Y.trace) • (1 : CMatrix (Fin D))

/-- A fresh field has the positivity bound. -/
theorem IsFresh.effectLE {K : Lab → CMatrix (Fin D)} {f : TC.Lens Lab W} {w : ℝ}
    (h : IsFresh K f w) : EffectLE K f w := by
  classical
  obtain ⟨M, hM, hE⟩ := h
  intro Y hY
  rw [hE Y]
  obtain ⟨htr, htr0⟩ := LAppExceptionalAAux.trace_eq_ofReal_re_of_posSemidef hY
  rw [Matrix.le_iff] at hM ⊢
  have heq : ((w : ℂ) * Y.trace) • (1 : CMatrix (Fin D)) - Y.trace • M =
      (Y.trace.re : ℂ) • ((w : ℂ) • (1 : CMatrix (Fin D)) - M) := by
    conv_lhs => rw [htr]
    rw [smul_sub, mul_comm (w : ℂ), mul_smul]
  rw [heq]
  exact hM.smul (Complex.nonneg_iff.mpr ⟨htr0, rfl⟩)

/-- A fresh field of weight `z / n` with `n = |W|` is present with effect at most `z`: "the tag
has effect at most `zI` on the input". -/
theorem IsFresh.labelEffect_op_one_le [DecidableEq W] {K : Lab → CMatrix (Fin D)}
    {f : TC.Lens Lab W} {n : ℕ} (hn : Fintype.card W = n) {z : ℝ} (hz : 0 ≤ z)
    (h : IsFresh K f (z / n)) : labelEffect K (f.op 1) ≤ (z : ℂ) • (1 : CMatrix (Fin D)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    have h0 : f.op (1 : Matrix W W ℂ) = 0 := by
      ext l l'
      rw [TC.Lens.op_apply, Matrix.zero_apply]
      cases hl : f.link l l' with
      | none => rfl
      | some p => exact hE.elim p.1
    rw [h0, labelEffect_zero, Matrix.le_iff, sub_zero]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hz, rfl⟩)
  · have h1 := h.effectLE 1 Matrix.PosSemidef.one
    have htr : (1 : Matrix W W ℂ).trace = (n : ℂ) := by
      simp [Matrix.trace, hn]
    have hc : ((z / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) = (z : ℂ) := by
      exact_mod_cast div_mul_cancel₀ z (Nat.cast_ne_zero.mpr hnpos.ne')
    rwa [htr, hc] at h1

end Effects

/-! ### Fields of one box at the slots of the protocol -/

section Slots

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  {P : TC.Protocol D In Out} {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB]
  [DecidableEq LB]
  {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ} {W : Type*}

/-- At a slot of box `A` a field `fA.sum fB` of the labels `LA ⊕ LB` sees only box `A`. -/
theorem labelEffect_slotKraus_of_false {s : Fin P.L} (hs : P.pattern s = false)
    (fA : TC.Lens LA W) (fB : TC.Lens LB W) (E : Matrix W W ℂ) :
    labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) ((fA.sum fB).op E) =
      labelEffect (TC.krausOf VA) (fA.op E) := by
  simp only [labelEffect, TC.Protocol.slotKraus, hs, Fintype.sum_sum_type,
    TC.Protocol.boxKraus_false_inr, TC.Protocol.boxKraus_false_inl, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, smul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [TC.Lens.op_apply, TC.Lens.op_apply, LAppExceptionalAAux.link_sum_inl]

/-- At a slot of box `B` a field `fA.sum fB` of the labels `LA ⊕ LB` sees only box `B`. -/
theorem labelEffect_slotKraus_of_true {s : Fin P.L} (hs : P.pattern s = true)
    (fA : TC.Lens LA W) (fB : TC.Lens LB W) (E : Matrix W W ℂ) :
    labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) ((fA.sum fB).op E) =
      labelEffect (TC.krausOf VB) (fB.op E) := by
  simp only [labelEffect, TC.Protocol.slotKraus, hs, Fintype.sum_sum_type,
    TC.Protocol.boxKraus_true_inl, TC.Protocol.boxKraus_true_inr, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, smul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [TC.Lens.op_apply, TC.Lens.op_apply, LAppExceptionalAAux.link_sum_inr]

variable [Fintype W]

theorem IsFresh.slot_of_false {s : Fin P.L} (hs : P.pattern s = false) {fA : TC.Lens LA W}
    {fB : TC.Lens LB W} {w : ℝ} (h : IsFresh (TC.krausOf VA) fA w) :
    IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (fA.sum fB) w := by
  obtain ⟨M, hM, hE⟩ := h
  exact ⟨M, hM, fun E => by rw [labelEffect_slotKraus_of_false hs fA fB E, hE]⟩

theorem IsFresh.slot_of_true {s : Fin P.L} (hs : P.pattern s = true) {fA : TC.Lens LA W}
    {fB : TC.Lens LB W} {w : ℝ} (h : IsFresh (TC.krausOf VB) fB w) :
    IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (fA.sum fB) w := by
  obtain ⟨M, hM, hE⟩ := h
  exact ⟨M, hM, fun E => by rw [labelEffect_slotKraus_of_true hs fA fB E, hE]⟩

theorem EffectLE.slot_of_false {s : Fin P.L} (hs : P.pattern s = false) {fA : TC.Lens LA W}
    {fB : TC.Lens LB W} {w : ℝ} (h : EffectLE (TC.krausOf VA) fA w) :
    EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (fA.sum fB) w := fun Y hY => by
  rw [labelEffect_slotKraus_of_false hs fA fB Y]
  exact h Y hY

theorem EffectLE.slot_of_true {s : Fin P.L} (hs : P.pattern s = true) {fA : TC.Lens LA W}
    {fB : TC.Lens LB W} {w : ℝ} (h : EffectLE (TC.krausOf VB) fB w) :
    EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (fA.sum fB) w := fun Y hY => by
  rw [labelEffect_slotKraus_of_true hs fA fB Y]
  exact h Y hY

end Slots

/-! ### The sites of the slots -/

section SlotFamily

variable (R : Type*) {L : ℕ} {Lab W : Type*}

/-- **The list of a label field**: site `s` is the field `g s` of the label in environment
register `s` (absent where the register is blank or the label has no such field), on the
reference and the environment `R × TC.Env L Lab`. -/
def slotFamily (g : Fin L → TC.Lens Lab W) (hg : ∀ s, (g s).Lawful) :
    SiteFamily (R × TC.Env L Lab) (Fin L) W where
  lens s := (TC.Lens.pi s (g s).option).snd
  lawful s := ((hg s).option.pi s).snd
  indep s t hst := (TC.Lens.indep_pi_of_ne hst (g s).option (g t).option).snd

@[simp] theorem slotFamily_lens (g : Fin L → TC.Lens Lab W) (hg : ∀ s, (g s).Lawful)
    (s : Fin L) : (slotFamily R g hg).lens s = (TC.Lens.pi s (g s).option).snd :=
  rfl

theorem slotFamily_get (g : Fin L → TC.Lens Lab W) (hg : ∀ s, (g s).Lawful) (s : Fin L)
    (q : R × TC.Env L Lab) : ((slotFamily R g hg).lens s).get q = (q.2 s).bind (g s).get :=
  rfl

end SlotFamily

namespace LAppExceptionalAAux

theorem piKron_posSemidef {κ W : Type*} [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {Y : κ → CMatrix W} (hY : ∀ i, (Y i).PosSemidef) : (piKron Y).PosSemidef := by
  have hfac : ∀ i, ∃ X : CMatrix W, Y i = Xᴴ * X := fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hY i).nonneg
  choose X hX using hfac
  have heq : piKron Y = (piKron X)ᴴ * piKron X := by
    ext x y
    rw [piKron_apply, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, piKron_apply, hX, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    have hprod := Fintype.prod_sum (fun i (z : W) => star (X i z (x i)) * X i z (y i))
    refine hprod.trans (Finset.sum_congr rfl fun z _ => ?_)
    rw [Finset.prod_mul_distrib, star_prod]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem suppLT_lens_op {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] {P : TC.Protocol D In Out} {R : Type} [DecidableEq R] {LA LB W : Type}
    [DecidableEq LA] [DecidableEq LB] (g : Fin P.L → TC.Lens (LA ⊕ LB) W)
    (hg : ∀ s, (g s).Lawful) {S : Finset (Fin P.L)} {τ : ℕ}
    (hτ : ∀ t ∈ S, (t : ℕ) < τ) (Y : CMatrix (S → W)) :
    LC.SuppLT τ (((slotFamily R g hg).lensOn S).op Y) := by
  let F := slotFamily R g hg
  have hget_cut : ∀ (r : R) (κ : TC.Env P.L (LA ⊕ LB)),
      (F.lensOn S).get (r, LC.cutEnv τ κ) = (F.lensOn S).get (r, κ) := by
    intro r κ
    have hsite : ∀ t ∈ S, (F.lens t).get (r, LC.cutEnv τ κ) = (F.lens t).get (r, κ) := by
      intro t ht
      change (LC.cutEnv τ κ t).bind (g t).get = (κ t).bind (g t).get
      rw [cutEnv_eq_of_lt (hτ t ht)]
    by_cases hp : ∀ t : S, ((F.lens t.1).get (r, κ)).isSome
    · have hp' : ∀ t : S, ((F.lens t.1).get (r, LC.cutEnv τ κ)).isSome := fun t => by
        rw [hsite t.1 t.2]; exact hp t
      dsimp only [SiteFamily.lensOn]
      rw [dif_pos hp', dif_pos hp, Option.some.injEq]
      funext t; simp only [hsite t.1 t.2]
    · have hp' : ¬ ∀ t : S, ((F.lens t.1).get (r, LC.cutEnv τ κ)).isSome := fun h => hp fun t => by
        rw [← hsite t.1 t.2]; exact h t
      dsimp only [SiteFamily.lensOn]
      rw [dif_neg hp', dif_neg hp]
  have hfold_cut : ∀ (l : List (Fin P.L × W)) (r : R) (κ : TC.Env P.L (LA ⊕ LB)),
      (∀ p ∈ l, (p.1 : ℕ) < τ) →
      l.foldr (fun p ω' => (F.lens p.1).set ω' p.2) (r, LC.cutEnv τ κ) =
        ((l.foldr (fun p ω' => (F.lens p.1).set ω' p.2) (r, κ)).1,
          LC.cutEnv τ (l.foldr (fun p ω' => (F.lens p.1).set ω' p.2) (r, κ)).2) := by
    intro l r κ hl
    induction l with
    | nil => rfl
    | cons p t ih =>
      simp only [List.foldr_cons]
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      set ω' := t.foldr (fun q ω' => (F.lens q.1).set ω' q.2) (r, κ)
      have hp := hl p (List.mem_cons_self ..)
      refine Prod.ext rfl ?_
      change Function.update (LC.cutEnv τ ω'.2) p.1 ((g p.1).option.set (LC.cutEnv τ ω'.2 p.1) p.2) =
        LC.cutEnv τ (Function.update ω'.2 p.1 ((g p.1).option.set (ω'.2 p.1) p.2))
      rw [cutEnv_eq_of_lt hp, cutEnv_update_of_lt hp]
  have hfold_ge : ∀ (l : List (Fin P.L × W)) (r : R) (κ : TC.Env P.L (LA ⊕ LB)) (j : Fin P.L),
      (∀ p ∈ l, p.1 ≠ j) →
      (l.foldr (fun p ω' => (F.lens p.1).set ω' p.2) (r, κ)).2 j = κ j := by
    intro l r κ j hl
    induction l with
    | nil => rfl
    | cons p t ih =>
      simp only [List.foldr_cons]
      change Function.update (t.foldr (fun q ω' => (F.lens q.1).set ω' q.2) (r, κ)).2 p.1 _ j = κ j
      rw [Function.update_of_ne (hl p (List.mem_cons_self ..)).symm]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hset_ge : ∀ (r : R) (κ : TC.Env P.L (LA ⊕ LB)) (f : S → W) (j : Fin P.L),
      τ ≤ (j : ℕ) → ((F.lensOn S).set (r, κ) f).2 j = κ j := by
    intro r κ f j hj
    by_cases hp : ∀ t : S, ((F.lens t.1).get (r, κ)).isSome
    · have : (F.lensOn S).set (r, κ) f = F.writeOn S f (r, κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_pos hp
      have hfm : F.writeOn S f (r, κ) =
          (S.attach.toList.map fun t : S => (t.1, f t)).foldr
            (fun (p : Fin P.L × W) ω' => (F.lens p.1).set ω' p.2) (r, κ) :=
        (List.foldr_map (f := fun (t : S) => (t.1, f t))
          (g := fun (p : Fin P.L × W) ω' => (F.lens p.1).set ω' p.2)).symm
      rw [this, hfm]
      exact hfold_ge _ r κ j fun p hp' => by
        rw [List.mem_map] at hp'
        obtain ⟨t, _, rfl⟩ := hp'
        have ht := hτ t.1 t.2
        intro heq; dsimp only at heq; rw [heq] at ht; omega
    · have : (F.lensOn S).set (r, κ) f = (r, κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_neg hp
      rw [this]
  have hset_cut : ∀ (r : R) (κ : TC.Env P.L (LA ⊕ LB)) (f : S → W),
      (F.lensOn S).set (r, LC.cutEnv τ κ) f =
        (((F.lensOn S).set (r, κ) f).1, LC.cutEnv τ ((F.lensOn S).set (r, κ) f).2) := by
    intro r κ f
    have hiff : (∀ t : S, ((F.lens t.1).get (r, LC.cutEnv τ κ)).isSome) ↔
        (∀ t : S, ((F.lens t.1).get (r, κ)).isSome) :=
      forall_congr' fun t => by
        change ((LC.cutEnv τ κ t.1).bind (g t.1).get).isSome ↔ _
        rw [cutEnv_eq_of_lt (hτ t.1 t.2)]
        rfl
    by_cases hp : ∀ t : S, ((F.lens t.1).get (r, κ)).isSome
    · have h1 : (F.lensOn S).set (r, LC.cutEnv τ κ) f = F.writeOn S f (r, LC.cutEnv τ κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_pos (hiff.mpr hp)
      have h2 : (F.lensOn S).set (r, κ) f = F.writeOn S f (r, κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_pos hp
      have hfm : ∀ ω₀, F.writeOn S f ω₀ =
          (S.attach.toList.map fun t : S => (t.1, f t)).foldr
            (fun (p : Fin P.L × W) ω' => (F.lens p.1).set ω' p.2) ω₀ := fun ω₀ =>
        (List.foldr_map (f := fun (t : S) => (t.1, f t))
          (g := fun (p : Fin P.L × W) ω' => (F.lens p.1).set ω' p.2)).symm
      rw [h1, h2, hfm, hfm]
      exact hfold_cut _ r κ fun p hp' => by
        rw [List.mem_map] at hp'
        obtain ⟨t, _, rfl⟩ := hp'
        exact hτ t.1 t.2
    · have h1 : (F.lensOn S).set (r, LC.cutEnv τ κ) f = (r, LC.cutEnv τ κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_neg (mt hiff.mp hp)
      have h2 : (F.lensOn S).set (r, κ) f = (r, κ) := by
        dsimp only [SiteFamily.lensOn]; exact if_neg hp
      rw [h1, h2]
  intro r r' κ κ'
  rw [TC.Lens.op_apply, TC.Lens.op_apply]
  by_cases hagree : ∀ j : Fin P.L, τ ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hagree]
    have hlink : (F.lensOn S).link (r, κ) (r', κ') =
        (F.lensOn S).link (r, LC.cutEnv τ κ) (r', LC.cutEnv τ κ') := by
      cases h1 : (F.lensOn S).get (r, κ) with
      | none =>
        rw [TC.Lens.link_of_get_left_eq_none h1,
          TC.Lens.link_of_get_left_eq_none ((hget_cut r κ).trans h1)]
      | some f =>
        cases h2 : (F.lensOn S).get (r', κ') with
        | none =>
          rw [TC.Lens.link_of_get_right_eq_none h2,
            TC.Lens.link_of_get_right_eq_none ((hget_cut r' κ').trans h2)]
        | some f' =>
          rw [TC.Lens.link_of_get h1 h2,
            TC.Lens.link_of_get ((hget_cut r κ).trans h1) ((hget_cut r' κ').trans h2), hset_cut]
          have heq_iff : (F.lensOn S).set (r, κ) f' = (r', κ') ↔
              (((F.lensOn S).set (r, κ) f').1, LC.cutEnv τ ((F.lensOn S).set (r, κ) f').2) =
                (r', LC.cutEnv τ κ') := by
            constructor
            · intro h; rw [h]
            · intro h
              obtain ⟨hfst, hsnd⟩ := Prod.mk.inj h
              refine Prod.ext hfst (funext fun j => ?_)
              by_cases hj : (j : ℕ) < τ
              · have := congrFun hsnd j
                simpa [LC.cutEnv_apply, hj] using this
              · rw [hset_ge r κ f' j (not_lt.mp hj), hagree j (not_lt.mp hj)]
          by_cases hs : (F.lensOn S).set (r, κ) f' = (r', κ')
          · rw [if_pos hs, if_pos (heq_iff.mp hs)]
          · rw [if_neg hs, if_neg (mt heq_iff.mpr hs)]
    rw [hlink]
  · rw [if_neg hagree]
    cases hl : (F.lensOn S).link (r, κ) (r', κ') with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨_, hset_eq⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful S)).mp hl
      apply hagree
      intro j hj
      rw [← hset_ge r κ p.2 j hj, hset_eq]

/-- Lift a data-register matrix to `LC.Omega`. -/
def dataLift {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) {R LA LB : Type} [DecidableEq R]
    [DecidableEq LA] [DecidableEq LB]
    (M : CMatrix (Fin D)) : CMatrix (LC.Omega P R LA LB) :=
  (M ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB)))

theorem dataLift_mul_liftRun {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (M : CMatrix (Fin D)) (Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    dataLift P M * LC.liftRun P Z = (M ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ Z := by
  simp only [dataLift, LC.liftRun, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem dataLift_one {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [DecidableEq R] [DecidableEq LA] [DecidableEq LB] :
    dataLift (R := R) (LA := LA) (LB := LB) P (1 : CMatrix (Fin D)) = 1 := by
  ext ⟨⟨x₁, m₁⟩, q₁⟩ ⟨⟨x₂, m₂⟩, q₂⟩
  simp only [dataLift, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x₁ = x₂ <;> by_cases h2 : m₁ = m₂ <;> by_cases h3 : q₁ = q₂ <;> simp [h1, h2, h3]

theorem dataLift_smul {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [DecidableEq R] [DecidableEq LA] [DecidableEq LB]
    (c : ℂ) (M : CMatrix (Fin D)) :
    dataLift (R := R) (LA := LA) (LB := LB) P (c • M) =
      c • dataLift (R := R) (LA := LA) (LB := LB) P M := by
  ext ⟨⟨x₁, m₁⟩, q₁⟩ ⟨⟨x₂, m₂⟩, q₂⟩
  simp only [dataLift, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem dataLift_sub {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [DecidableEq R] [DecidableEq LA] [DecidableEq LB]
    (M N : CMatrix (Fin D)) :
    dataLift (R := R) (LA := LA) (LB := LB) P (M - N) =
      dataLift (R := R) (LA := LA) (LB := LB) P M -
        dataLift (R := R) (LA := LA) (LB := LB) P N := by
  ext ⟨⟨x₁, m₁⟩, q₁⟩ ⟨⟨x₂, m₂⟩, q₂⟩
  simp only [dataLift, Matrix.kronecker_apply, Matrix.sub_apply]
  ring

theorem dataLift_mul_liftRun_re_le {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {M : CMatrix (Fin D)} {c : ℝ} (hM : M ≤ (c : ℂ) • (1 : CMatrix (Fin D)))
    {Z : CMatrix (R × TC.Env P.L (LA ⊕ LB))} (hZ : Z.PosSemidef)
    (h : LC.Omega P R LA LB → ℂ) :
    (star h ⬝ᵥ ((dataLift P M * LC.liftRun P Z) *ᵥ h)).re ≤
      c * (star h ⬝ᵥ (LC.liftRun P Z *ᵥ h)).re := by
  have hdiff : ((c : ℂ) • (1 : CMatrix (Fin D)) - M).PosSemidef := Matrix.le_iff.mp hM
  have hpsd : (dataLift P ((c : ℂ) • 1 - M) * LC.liftRun P Z).PosSemidef := by
    rw [dataLift_mul_liftRun]
    exact posSemidef_kronecker (posSemidef_kronecker hdiff Matrix.PosSemidef.one) hZ
  have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg h)).1
  rw [dataLift_sub, dataLift_smul, dataLift_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
  linarith

/-- Conjugating a single-slot label test by `slotOp s` yields `labelEffect` on the data register
times `blankProj s`. -/
theorem slotOp_adj_mul_liftRun_lens_mul_slotOp {D : ℕ} {In Out : Type} [Fintype In]
    [DecidableEq In] [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R LA LB W : Type} [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA]
    [Fintype LB] [DecidableEq LB] [DecidableEq W]
    (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)
    (s : Fin P.L) (f : TC.Lens (LA ⊕ LB) W) (E : Matrix W W ℂ) :
    (LC.slotOp P R VA VB s)ᴴ *
        LC.liftRun P ((TC.Lens.pi s f.option).snd.op E) *
        LC.slotOp P R VA VB s =
      dataLift P (labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (f.op E)) *
        LC.blankProj P R LA LB s := by
  let K := P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  have hRHS : (dataLift (R := R) (LA := LA) (LB := LB) P (labelEffect K (f.op E)) *
        LC.blankProj P R LA LB s : CMatrix (LC.Omega P R LA LB))
      ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ s = none then
        labelEffect K (f.op E) x₁ x₂
      else 0 := by
    rw [LC.blankProj, Matrix.mul_diagonal]
    simp only [dataLift, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hm : m₁ = m₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hκ : κ₁ = κ₂
    · subst hm; subst hr; subst hκ
      by_cases hb : κ₁ s = none <;> simp [hb]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
    · simp [hm, hr, hκ]
  rw [hRHS]
  have hlink_slot : ∀ (r' r'' : R) (κ' κ'' : TC.Env P.L (LA ⊕ LB)),
      (TC.Lens.pi s f.option).snd.link (r', κ') (r'', κ'') =
        if r' = r'' ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
          f.option.link (κ' s) (κ'' s)
        else none := by
    intro r' r'' κ' κ''
    cases h1 : f.option.get (κ' s) with
    | none =>
      have h1' : (TC.Lens.pi s f.option).snd.get (r', κ') = none := h1
      rw [TC.Lens.link_of_get_left_eq_none h1', TC.Lens.link_of_get_left_eq_none h1, ite_self]
    | some v =>
      cases h2 : f.option.get (κ'' s) with
      | none =>
        have h2' : (TC.Lens.pi s f.option).snd.get (r'', κ'') = none := h2
        rw [TC.Lens.link_of_get_right_eq_none h2', TC.Lens.link_of_get_right_eq_none h2, ite_self]
      | some v' =>
        have h1' : (TC.Lens.pi s f.option).snd.get (r', κ') = some v := h1
        have h2' : (TC.Lens.pi s f.option).snd.get (r'', κ'') = some v' := h2
        rw [TC.Lens.link_of_get h1' h2', TC.Lens.link_of_get h1 h2]
        by_cases hcond : r' = r'' ∧ ∀ k, k ≠ s → κ' k = κ'' k
        · rw [if_pos hcond]
          have hset_eq : (TC.Lens.pi s f.option).snd.set (r', κ') v' = (r'', κ'') ↔
              f.option.set (κ' s) v' = κ'' s := by
            constructor
            · intro h; have := congrFun (Prod.mk.inj h).2 s
              simpa [TC.Lens.snd, TC.Lens.pi] using this
            · intro h
              refine Prod.ext hcond.1 (funext fun k => ?_)
              by_cases hk : k = s
              · subst hk; simpa [TC.Lens.snd, TC.Lens.pi] using h
              · simp [TC.Lens.snd, TC.Lens.pi, Function.update_of_ne hk, hcond.2 k hk]
          by_cases hs : f.option.set (κ' s) v' = κ'' s
          · rw [if_pos (hset_eq.mpr hs), if_pos hs]
          · rw [if_neg (mt hset_eq.mp hs), if_neg hs]
        · rw [if_neg hcond, if_neg]
          intro h
          apply hcond
          refine ⟨(Prod.mk.inj h).1, fun k hk => ?_⟩
          have := congrFun (Prod.mk.inj h).2 k
          simpa [TC.Lens.snd, TC.Lens.pi, Function.update_of_ne hk] using this
  have hLHS : ((LC.slotOp P R VA VB s)ᴴ *
      LC.liftRun P ((TC.Lens.pi s f.option).snd.op E) *
      LC.slotOp P R VA VB s : CMatrix (LC.Omega P R LA LB))
      ((x₁, m₁), r₁, κ₁) ((x₂, m₂), r₂, κ₂) =
      ∑ x' : Fin D, ∑ κ' : TC.Env P.L (LA ⊕ LB), ∑ κ'' : TC.Env P.L (LA ⊕ LB),
        if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₂ ∧
            m₁ = m₂ ∧ r₁ = r₂ ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
          star ((κ' s).elim 0 fun l => K l x' x₁) *
            ((f.option.link (κ' s) (κ'' s)).elim 0 fun p => E p.1 p.2) *
            ((κ'' s).elim 0 fun l' => K l' x' x₂)
        else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep1 : ∀ (a : Fin D × P.Mem) (r'' : R) (κ'' : TC.Env P.L (LA ⊕ LB)),
        ((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P ((TC.Lens.pi s f.option).snd.op E) :
            CMatrix (LC.Omega P R LA LB))
            ((x₁, m₁), r₁, κ₁) (a, r'', κ'') *
          LC.slotOp P R VA VB s (a, r'', κ'') ((x₂, m₂), r₂, κ₂) =
        ∑ κ' : TC.Env P.L (LA ⊕ LB),
          if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₂ ∧
              a.2 = m₁ ∧ a.2 = m₂ ∧ r₁ = r'' ∧ r'' = r₂ ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
            star ((κ' s).elim 0 fun l => K l a.1 x₁) *
              ((f.option.link (κ' s) (κ'' s)).elim 0 fun p => E p.1 p.2) *
              ((κ'' s).elim 0 fun l' => K l' a.1 x₂)
          else 0 := by
      intro ⟨x', m'⟩ r'' κ''
      rw [Matrix.mul_apply]
      simp_rw [Fintype.sum_prod_type, Matrix.conjTranspose_apply, LC.slotOp_apply,
        LC.liftRun_apply, TC.Lens.op_apply, hlink_slot]
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun κ' _ => ?_
            by_cases h1 : m' = m₁ ∧ Function.update κ' s none = κ₁
            · by_cases h2 : r₁ = r'' ∧ ∀ k, k ≠ s → κ' k = κ'' k
              · by_cases h3 : m' = m₂ ∧ r'' = r₂ ∧ Function.update κ'' s none = κ₂
                · have hm : m₁ = m₂ := h1.1.symm.trans h3.1
                  simp [h1, h2, h3, hm, K]
                  split_ifs <;> first | rfl | exact absurd h2.2 ‹_›
                · simp [h1, h2]
                  rw [if_neg (by intro h; exact h3 ⟨h1.1.trans h.1, h.2.1, h.2.2⟩),
                      if_neg (by intro h; exact h3 ⟨h1.1.trans h.2.1, h.2.2.1, h.1⟩)]
              · simp [h1, h2]; tauto
            · simp [h1]; tauto
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun κ' _ => by simp [hr']
          · intro h; exact absurd (Finset.mem_univ r₁) h
        · intro m''' _ hm'''
          exact Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => by
            simp [hm''']
        · intro h; exact absurd (Finset.mem_univ m') h
      · intro x''' _ hx'''
        exact Finset.sum_eq_zero fun m''' _ => Finset.sum_eq_zero fun r' _ =>
          Finset.sum_eq_zero fun κ' _ => by simp [hx''']
      · intro h; exact absurd (Finset.mem_univ x') h
    simp_rw [Fintype.sum_prod_type]
    calc ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
          ((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P ((TC.Lens.pi s f.option).snd.op E) :
              CMatrix (LC.Omega P R LA LB))
              ((x₁, m₁), r₁, κ₁) ((x', m'), r'', κ'') *
            LC.slotOp P R VA VB s ((x', m'), r'', κ'') ((x₂, m₂), r₂, κ₂)
        = ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r'' : R, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
            ∑ κ' : TC.Env P.L (LA ⊕ LB),
              if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₂ ∧
                  m' = m₁ ∧ m' = m₂ ∧ r₁ = r'' ∧ r'' = r₂ ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
                star ((κ' s).elim 0 fun l => K l x' x₁) *
                  ((f.option.link (κ' s) (κ'' s)).elim 0 fun p => E p.1 p.2) *
                  ((κ'' s).elim 0 fun l' => K l' x' x₂)
              else 0 := by
          simp_rw [hstep1]
      _ = ∑ x' : Fin D, ∑ κ' : TC.Env P.L (LA ⊕ LB), ∑ κ'' : TC.Env P.L (LA ⊕ LB),
            if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₂ ∧
                m₁ = m₂ ∧ r₁ = r₂ ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
              star ((κ' s).elim 0 fun l => K l x' x₁) *
                ((f.option.link (κ' s) (κ'' s)).elim 0 fun p => E p.1 p.2) *
                ((κ'' s).elim 0 fun l' => K l' x' x₂)
            else 0 := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_eq_single m₁]
          · rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun κ'' _ => ?_
              by_cases hc : Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₂ ∧
                  m₁ = m₂ ∧ r₁ = r₂ ∧ (∀ k, k ≠ s → κ' k = κ'' k) <;> simp [hc]
            · intro r'' _ hr''
              exact Finset.sum_eq_zero fun κ'' _ => Finset.sum_eq_zero fun κ' _ => by
                simp [hr''.symm]
            · intro h; exact absurd (Finset.mem_univ r₁) h
          · intro m' _ hm'
            exact Finset.sum_eq_zero fun r'' _ => Finset.sum_eq_zero fun κ'' _ =>
              Finset.sum_eq_zero fun κ' _ => by simp [hm']
          · intro h; exact absurd (Finset.mem_univ m₁) h
  rw [hLHS]
  by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂ ∧ κ₁ s = none
  · obtain ⟨rfl, rfl, rfl, hblank⟩ := hcond
    rw [if_pos ⟨rfl, rfl, rfl, hblank⟩]
    have hsum_env : ∀ (g : TC.Env P.L (LA ⊕ LB) → TC.Env P.L (LA ⊕ LB) → ℂ),
        (∀ κ' κ'', (κ' s = none ∨ κ'' s = none) → g κ' κ'' = 0) →
        ∑ κ' : TC.Env P.L (LA ⊕ LB), ∑ κ'' : TC.Env P.L (LA ⊕ LB),
          (if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₁ ∧
              (∀ k, k ≠ s → κ' k = κ'' k) then g κ' κ'' else 0) =
        ∑ l : LA ⊕ LB, ∑ l' : LA ⊕ LB,
          g (Function.update κ₁ s (some l)) (Function.update κ₁ s (some l')) := by
      intro g hg
      have h1 : ∀ κ' : TC.Env P.L (LA ⊕ LB),
          ∑ κ'' : TC.Env P.L (LA ⊕ LB),
            (if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₁ ∧
                (∀ k, k ≠ s → κ' k = κ'' k) then g κ' κ'' else 0) =
          if Function.update κ' s none = κ₁ then
            ∑ l' : LA ⊕ LB, g κ' (Function.update κ₁ s (some l'))
          else 0 := by
        intro κ'
        by_cases hκ' : Function.update κ' s none = κ₁
        · rw [if_pos hκ']
          have hinj : Function.Injective (fun l' : LA ⊕ LB => Function.update κ₁ s (some l')) :=
            fun l₁ l₂ h => Option.some.inj (by simpa using congrFun h s)
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun l' : LA ⊕ LB => Function.update κ₁ s (some l')))]
          · rw [Finset.sum_image fun a _ b _ h => hinj h]
            refine Finset.sum_congr rfl fun l' _ => ?_
            have hu : Function.update (Function.update κ₁ s (some l')) s none = κ₁ := by
              rw [Function.update_idem]; exact Function.update_eq_self_iff.mpr hblank.symm
            have hne : ∀ k, k ≠ s → κ' k = Function.update κ₁ s (some l') k := fun k hk => by
              rw [Function.update_of_ne hk, ← hκ', Function.update_of_ne hk]
            rw [if_pos ⟨hκ', hu, hne⟩]
          · intro κ'' _ hnot
            split_ifs with hc
            · cases hks : κ'' s with
              | none => exact hg κ' κ'' (Or.inr hks)
              | some l' =>
                exfalso; apply hnot
                refine Finset.mem_image.mpr ⟨l', Finset.mem_univ l', funext fun k => ?_⟩
                by_cases hk : k = s
                · subst hk; simp [hks]
                · rw [Function.update_of_ne hk, ← hc.2.1, Function.update_of_ne hk]
            · rfl
        · rw [if_neg hκ']
          exact Finset.sum_eq_zero fun κ'' _ => by simp [hκ']
      simp_rw [h1]
      have hinj : Function.Injective (fun l : LA ⊕ LB => Function.update κ₁ s (some l)) :=
        fun l₁ l₂ h => Option.some.inj (by simpa using congrFun h s)
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun l : LA ⊕ LB => Function.update κ₁ s (some l)))]
      · rw [Finset.sum_image fun a _ b _ h => hinj h]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hu : Function.update (Function.update κ₁ s (some l)) s none = κ₁ := by
          rw [Function.update_idem]; exact Function.update_eq_self_iff.mpr hblank.symm
        rw [if_pos hu]
      · intro κ' _ hnot
        split_ifs with hκ'
        · cases hks : κ' s with
          | none => exact Finset.sum_eq_zero fun l' _ => hg κ' _ (Or.inl hks)
          | some l =>
            exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, funext fun k => ?_⟩
            by_cases hk : k = s
            · subst hk; simp [hks]
            · rw [Function.update_of_ne hk, ← hκ', Function.update_of_ne hk]
        · rfl
    have hsum : ∀ x' : Fin D,
        ∑ κ' : TC.Env P.L (LA ⊕ LB), ∑ κ'' : TC.Env P.L (LA ⊕ LB),
          (if Function.update κ' s none = κ₁ ∧ Function.update κ'' s none = κ₁ ∧
              True ∧ True ∧ (∀ k, k ≠ s → κ' k = κ'' k) then
            star ((κ' s).elim 0 fun l => K l x' x₁) *
              ((f.option.link (κ' s) (κ'' s)).elim 0 fun p => E p.1 p.2) *
              ((κ'' s).elim 0 fun l' => K l' x' x₂)
          else 0) =
        ∑ l : LA ⊕ LB, ∑ l' : LA ⊕ LB,
          f.op E l l' * (star (K l x' x₁) * K l' x' x₂) := by
      intro x'
      simp only [true_and]
      rw [hsum_env _ (fun κ' κ'' h => by rcases h with h | h <;> simp [h])]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
      simp only [Function.update_self, Option.elim_some]
      have hopt_link : f.option.link (some l) (some l') = f.link l l' := by
        cases h1 : f.get l with
        | none =>
          rw [TC.Lens.link_of_get_left_eq_none (show f.option.get (some l) = none from h1),
            TC.Lens.link_of_get_left_eq_none h1]
        | some v =>
          cases h2 : f.get l' with
          | none =>
            rw [TC.Lens.link_of_get_right_eq_none (show f.option.get (some l') = none from h2),
              TC.Lens.link_of_get_right_eq_none h2]
          | some v' =>
            rw [TC.Lens.link_of_get (show f.option.get (some l) = some v from h1)
                  (show f.option.get (some l') = some v' from h2),
                TC.Lens.link_of_get h1 h2]
            simp [TC.Lens.option]
      rw [hopt_link, ← TC.Lens.op_apply]
      ring
    simp_rw [hsum]
    rw [labelEffect]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun κ' _ =>
      Finset.sum_eq_zero fun κ'' _ => ?_
    split_ifs with hc
    · exfalso; apply hcond
      refine ⟨hc.2.2.1, hc.2.2.2.1, ?_, ?_⟩
      · funext k
        by_cases hk : k = s
        · subst hk
          have h1 := congrFun hc.1 k; have h2 := congrFun hc.2.1 k
          simp only [Function.update_self] at h1 h2
          exact h1.symm.trans h2
        · have h1 := congrFun hc.1 k; have h2 := congrFun hc.2.1 k
          rw [Function.update_of_ne hk] at h1 h2
          rw [← h1, ← h2, hc.2.2.2.2 k hk]
      · have h1 := congrFun hc.1 s
        simpa [Function.update_self] using h1.symm
    · rfl

theorem liftRun_sum {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} {ι : Type*} (s : Finset ι)
    (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    LC.liftRun P (∑ i ∈ s, X i) = ∑ i ∈ s, LC.liftRun P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LC.liftRun_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, LC.liftRun_add, ih, Finset.sum_insert ha]

theorem inner_mulVec_conj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : CMatrix m) (x y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * B * A) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

end LAppExceptionalAAux

/-! ### Expectations in the purified output -/

section Final

variable {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  (VA : Matrix (Fin D × LA) (Fin D) ℂ) (VB : Matrix (Fin D × LB) (Fin D) ℂ)

/-- **The expectation of a test** `X` on the reference and the environment in the purified
output of the run on `ψ` (before any restriction of the output):
`Re ⟨v, (1_{Out × Junk} ⊗ X) v⟩` with `v = LC.final P VA VB ψ`.  For a projection `X` it is the
mass of the event `X`. -/
def finalExp (ψ : In × R → ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) : ℝ :=
  (star (LC.final P VA VB ψ) ⬝ᵥ (LC.lift P X *ᵥ LC.final P VA VB ψ)).re

theorem finalExp_add (ψ : In × R → ℂ) (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    finalExp P VA VB ψ (X + Y) = finalExp P VA VB ψ X + finalExp P VA VB ψ Y := by
  simp only [finalExp, LC.lift_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem finalExp_sum (ψ : In × R → ℂ) {ι : Type*} (s : Finset ι)
    (X : ι → CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    finalExp P VA VB ψ (∑ i ∈ s, X i) = ∑ i ∈ s, finalExp P VA VB ψ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finalExp, LC.lift]
  | insert a s ha ih => rw [Finset.sum_insert ha, finalExp_add, ih, Finset.sum_insert ha]

theorem finalExp_smul (ψ : In × R → ℂ) (c : ℝ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    finalExp P VA VB ψ ((c : ℂ) • X) = c * finalExp P VA VB ψ X := by
  simp only [finalExp, LC.lift_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem finalExp_nonneg (ψ : In × R → ℂ) {X : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hX : X.PosSemidef) : 0 ≤ finalExp P VA VB ψ X := by
  have hpsd : (LC.lift P X).PosSemidef :=
    LAppExceptionalAAux.posSemidef_kronecker Matrix.PosSemidef.one hX
  exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (LC.final P VA VB ψ))).1

/-- Expectations are monotone in the test (Loewner order). -/
theorem finalExp_mono (ψ : In × R → ℂ) {X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (h : X ≤ Y) : finalExp P VA VB ψ X ≤ finalExp P VA VB ψ Y := by
  have hnn := finalExp_nonneg P VA VB ψ (Matrix.le_iff.mp h)
  have hsub : finalExp P VA VB ψ (Y - X) = finalExp P VA VB ψ Y - finalExp P VA VB ψ X := by
    rw [sub_eq_add_neg, finalExp_add, show -X = ((-1 : ℝ) : ℂ) • X by simp, finalExp_smul]
    ring
  linarith

/-- The total mass is `‖ψ‖²` for isometric boxes (LC H1). -/
theorem finalExp_one (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ 1 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [finalExp, LC.lift_one, Matrix.one_mulVec, LC.LCPurifiedAux.star_dotProduct_self,
    Complex.ofReal_re, LC.final_norm P VA VB hA hB]

/-- **Union bound** for two commuting projections: `1 - G G' ⪯ (1 - G) + (1 - G')`. -/
theorem finalExp_one_sub_mul_le (ψ : In × R → ℂ) {G G' : CMatrix (R × TC.Env P.L (LA ⊕ LB))}
    (hG : G.IsHermitian) (hGG : G * G = G) (hG' : G'.IsHermitian) (hGG' : G' * G' = G')
    (hc : Commute G G') :
    finalExp P VA VB ψ (1 - G * G') ≤
      finalExp P VA VB ψ (1 - G) + finalExp P VA VB ψ (1 - G') := by
  rw [← finalExp_add]
  refine finalExp_mono P VA VB ψ ?_
  rw [Matrix.le_iff]
  have heq : (1 - G) + (1 - G') - (1 - G * G') = (1 - G) * (1 - G') := by
    noncomm_ring
  rw [heq]
  have hH : ((1 - G) * (1 - G'))ᴴ = (1 - G) * (1 - G') := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hG.eq, hG'.eq]
    have hce := hc.eq
    noncomm_ring [hce]
  have hidem : ((1 - G) * (1 - G')) * ((1 - G) * (1 - G')) = (1 - G) * (1 - G') := by
    have hce := hc.eq
    have hc1 : (1 - G') * (1 - G) = (1 - G) * (1 - G') := by noncomm_ring [hce]
    have hi1 : (1 - G) * (1 - G) = 1 - G := by noncomm_ring [hGG]
    have hi2 : (1 - G') * (1 - G') = 1 - G' := by noncomm_ring [hGG']
    calc (1 - G) * (1 - G') * ((1 - G) * (1 - G'))
        = (1 - G) * ((1 - G') * (1 - G)) * (1 - G') := by simp only [Matrix.mul_assoc]
      _ = (1 - G) * ((1 - G) * (1 - G')) * (1 - G') := by rw [hc1]
      _ = ((1 - G) * (1 - G)) * ((1 - G') * (1 - G')) := by simp only [Matrix.mul_assoc]
      _ = (1 - G) * (1 - G') := by rw [hi1, hi2]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self ((1 - G) * (1 - G'))
  rwa [hH, hidem] at hpsd

/-! ### The fresh marginal `[L7]` and chronological testing -/

/-- **`[L7]` Fresh marginal.**  On slots `S` whose label fields `g s` are fresh with weight
`w = z / n` (`IsFresh` at the slot's Kraus family), the subnormalized marginal of the fields on
the event that all of them are present is `⪯ w ^ |S| I`: every test `Y ⪰ 0` on the joint field
of `S` has expectation at most `w ^ |S| Tr Y ‖ψ‖²`.  Adaptive inputs are allowed; no later tag is
conditioned on. -/
theorem fresh_marginal_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {w : ℝ}
    (hw : 0 ≤ w) (S : Finset (Fin P.L))
    (hS : ∀ s ∈ S, IsFresh (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) w)
    {Y : CMatrix (S → W)} (hY : Y.PosSemidef) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (((slotFamily R g hg).lensOn S).op Y) ≤
      w ^ S.card * Y.trace.re * ∑ x, ‖ψ x‖ ^ 2 := by
  induction hn : S.card generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hn
    subst hSe
    let e0 : (∅ : Finset (Fin P.L)) → W := fun i => (Finset.notMem_empty i.1 i.2).elim
    have hop : ((slotFamily R g hg).lensOn ∅).op Y = Y e0 e0 • (1 : CMatrix _) := by
      ext q q'
      have hget : ∀ a : R × TC.Env P.L (LA ⊕ LB), ((slotFamily R g hg).lensOn ∅).get a = some e0 :=
        fun a => (slotFamily R g hg).lensOn_get_eq_some_iff.mpr fun i =>
          (Finset.notMem_empty i.1 i.2).elim
      have hset : ∀ (a : R × TC.Env P.L (LA ⊕ LB)) (f : (∅ : Finset (Fin P.L)) → W),
          ((slotFamily R g hg).lensOn ∅).set a f = a := fun a f => by
        simp [SiteFamily.lensOn, SiteFamily.writeOn]
      rw [TC.Lens.op_apply, TC.Lens.link_of_get (hget q) (hget q'), hset, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hqq : q = q' <;> simp [hqq]
    have htr : Y.trace = Y e0 e0 := by
      rw [Matrix.trace, Finset.sum_eq_single e0]
      · rfl
      · intro f _ hf; exact absurd (funext fun i => (Finset.notMem_empty i.1 i.2).elim) hf
      · intro h; exact absurd (Finset.mem_univ e0) h
    obtain ⟨htr_re, _⟩ := LAppExceptionalAAux.trace_eq_ofReal_re_of_posSemidef hY
    rw [hop, ← htr, htr_re, finalExp_smul, finalExp_one P VA VB hA hB]
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let s : Fin P.L := S.max' hne
    have hs : s ∈ S := Finset.max'_mem S hne
    let S' : Finset (Fin P.L) := S.erase s
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hs, hn]; rfl
    have hS'_lt : ∀ t ∈ S', (t : ℕ) < (s : ℕ) := fun t ht => by
      have hle : t ≤ s := Finset.le_max' S t (Finset.mem_of_mem_erase ht)
      have hne' : t ≠ s := Finset.ne_of_mem_erase ht
      exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne' (Fin.ext h))
    have hS_lt : ∀ t ∈ S, (t : ℕ) < (s : ℕ) + 1 := fun t ht =>
      Nat.lt_succ_of_le (Fin.le_def.mp (Finset.le_max' S t ht))
    let F := slotFamily R g hg
    let X : CMatrix (R × TC.Env P.L (LA ⊕ LB)) := (F.lensOn S).op Y
    have hX_supp : LC.SuppLT ((s : ℕ) + 1) X := LAppExceptionalAAux.suppLT_lens_op g hg hS_lt Y
    let Y' : CMatrix (S' → W) := LAppExceptionalAAux.ptraceAt s Y
    have hY'_psd : Y'.PosSemidef := LAppExceptionalAAux.ptraceAt_posSemidef s hY
    let Z : CMatrix (R × TC.Env P.L (LA ⊕ LB)) := (F.lensOn S').op Y'
    have hZ_supp : LC.SuppLT (s : ℕ) Z := LAppExceptionalAAux.suppLT_lens_op g hg hS'_lt Y'
    have hZ_psd : Z.PosSemidef := LAppExceptionalAAux.lens_op_posSemidef (F.lensOn_lawful S') hY'_psd
    -- expand `X` along site `s` and `S'`
    let Ys : W → W → CMatrix (S' → W) := fun v₁ v₂ =>
      Y.submatrix (LAppExceptionalAAux.insertFn s v₁) (LAppExceptionalAAux.insertFn s v₂)
    have hX_expand : X = ∑ v₁ : W, ∑ v₂ : W,
        (F.lens s).op (Matrix.single v₁ v₂ 1) * (F.lensOn S').op (Ys v₁ v₂) := by
      change (F.lensOn S).op Y = _
      rw [LAppExceptionalAAux.lensOn_op_insert F hs Y]
      have hmat : Y.submatrix (LAppExceptionalAAux.insertEquiv hs)
          (LAppExceptionalAAux.insertEquiv hs) =
          ∑ v₁ : W, ∑ v₂ : W, Matrix.single v₁ v₂ (1 : ℂ) ⊗ₖ Ys v₁ v₂ := by
        ext ⟨w₁, f₁⟩ ⟨w₂, f₂⟩
        simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply,
          Matrix.single_apply, Ys]
        rw [Finset.sum_eq_single w₁]
        · rw [Finset.sum_eq_single w₂]
          · simp [LAppExceptionalAAux.insertEquiv]
          · intro v₂ _ hv₂; simp [hv₂]
          · intro h; exact absurd (Finset.mem_univ w₂) h
        · intro v₁ _ hv₁
          exact Finset.sum_eq_zero fun v₂ _ => by simp [hv₁]
        · intro h; exact absurd (Finset.mem_univ w₁) h
      rw [hmat, TC.Lens.op_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [TC.Lens.op_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      exact TC.Lens.op_pair_kronecker (F.lawful s) (F.lensOn_lawful S')
        (F.lensOn_indep_of fun t ht => F.indep t s (Finset.ne_of_mem_erase ht)).symm _ _
    obtain ⟨M, hM, hfresh_s⟩ := hS s hs
    -- step back from output to time `s`
    let hvec := LC.history P VA VB ψ (s : ℕ)
    have hblank : LC.blankProj P R LA LB s *ᵥ hvec = hvec :=
      LC.blankProj_mulVec_history P VA VB ψ le_rfl
    have hstep_eq : finalExp P VA VB ψ X =
        (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P M * LC.liftRun P Z) *ᵥ hvec)).re := by
      unfold finalExp
      rw [LC.cancel_backwards_final P VA VB hA hB hX_supp ψ ψ,
        LC.history_succ P VA VB ψ s.isLt]
      have hmid : star (LC.midOp P R LA LB s *ᵥ (LC.slotOp P R VA VB s *ᵥ hvec)) ⬝ᵥ
            (LC.liftRun P X *ᵥ (LC.midOp P R LA LB s *ᵥ (LC.slotOp P R VA VB s *ᵥ hvec))) =
          star hvec ⬝ᵥ (((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P X * LC.slotOp P R VA VB s) *ᵥ
            hvec) := by
        rw [LAppExceptionalAAux.inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
          LAppExceptionalAAux.inner_mulVec_conj]
      rw [hmid]
      congr 1; congr 1
      have hlift_sum : (LC.slotOp P R VA VB s)ᴴ * LC.liftRun P X * LC.slotOp P R VA VB s =
          ∑ v₁ : W, ∑ v₂ : W,
            ((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P ((F.lens s).op (Matrix.single v₁ v₂ 1)) *
              LC.slotOp P R VA VB s) * LC.liftRun P ((F.lensOn S').op (Ys v₁ v₂)) := by
        rw [hX_expand]
        simp_rw [LAppExceptionalAAux.liftRun_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
        have hsupp_ij : LC.SuppLT (s : ℕ) ((F.lensOn S').op (Ys v₁ v₂)) :=
          LAppExceptionalAAux.suppLT_lens_op g hg hS'_lt (Ys v₁ v₂)
        rw [LC.liftRun_mul, Matrix.mul_assoc (LC.slotOp P R VA VB s)ᴴ,
          Matrix.mul_assoc (LC.liftRun P ((F.lens s).op (Matrix.single v₁ v₂ 1))),
          LC.liftRun_mul_slotOp P VA VB hsupp_ij le_rfl]
        simp only [Matrix.mul_assoc]
      rw [hlift_sum, Matrix.sum_mulVec]
      have hterm : ∀ v₁ : W,
          (∑ v₂ : W, ((LC.slotOp P R VA VB s)ᴴ *
              LC.liftRun P ((F.lens s).op (Matrix.single v₁ v₂ (1 : ℂ))) * LC.slotOp P R VA VB s) *
              LC.liftRun P ((F.lensOn S').op (Ys v₁ v₂))) *ᵥ hvec =
          (LAppExceptionalAAux.dataLift P M * LC.liftRun P ((F.lensOn S').op (Ys v₁ v₁))) *ᵥ
            hvec := by
        intro v₁
        rw [Matrix.sum_mulVec, Finset.sum_eq_single v₁]
        · have hsupp_ii : LC.SuppLT (s : ℕ) ((F.lensOn S').op (Ys v₁ v₁)) :=
            LAppExceptionalAAux.suppLT_lens_op g hg hS'_lt (Ys v₁ v₁)
          have hslot := LAppExceptionalAAux.slotOp_adj_mul_liftRun_lens_mul_slotOp
            (R := R) P VA VB s (g s) (Matrix.single v₁ v₁ (1 : ℂ))
          rw [show (F.lens s).op (Matrix.single v₁ v₁ (1 : ℂ)) =
              (TC.Lens.pi s (g s).option).snd.op (Matrix.single v₁ v₁ (1 : ℂ)) from rfl,
            hslot, hfresh_s,
            show (Matrix.single v₁ v₁ (1 : ℂ)).trace = 1 by simp [Matrix.trace],
            one_smul, Matrix.mul_assoc, ← LC.liftRun_mul_blankProj P hsupp_ii le_rfl,
            ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hblank]
        · intro v₂ _ hv₂
          have hslot := LAppExceptionalAAux.slotOp_adj_mul_liftRun_lens_mul_slotOp
            (R := R) P VA VB s (g s) (Matrix.single v₁ v₂ (1 : ℂ))
          rw [show (F.lens s).op (Matrix.single v₁ v₂ (1 : ℂ)) =
              (TC.Lens.pi s (g s).option).snd.op (Matrix.single v₁ v₂ (1 : ℂ)) from rfl,
            hslot, hfresh_s,
            show (Matrix.single v₁ v₂ (1 : ℂ)).trace = 0 by
              simp [Matrix.trace, hv₂.symm],
            zero_smul]
          simp [LAppExceptionalAAux.dataLift]
        · intro h; exact absurd (Finset.mem_univ v₁) h
      simp_rw [hterm]
      rw [← Matrix.sum_mulVec, ← Matrix.mul_sum]
      congr 2
      have hZ_eq : Z = ∑ v : W, (F.lensOn S').op (Ys v v) := by
        change (F.lensOn S').op (LAppExceptionalAAux.ptraceAt s Y) = _
        rw [← TC.Lens.op_sum]
        congr 1; ext f₁ f₂; simp [LAppExceptionalAAux.ptraceAt, Ys, Matrix.sum_apply]
      rw [hZ_eq, LAppExceptionalAAux.liftRun_sum]
    rw [hstep_eq]
    calc (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P M * LC.liftRun P Z) *ᵥ hvec)).re
        ≤ w * (star hvec ⬝ᵥ (LC.liftRun P Z *ᵥ hvec)).re :=
          LAppExceptionalAAux.dataLift_mul_liftRun_re_le P hM hZ_psd hvec
      _ = w * finalExp P VA VB ψ Z := by
          rw [finalExp, LC.cancel_backwards_final P VA VB hA hB hZ_supp ψ ψ]
      _ ≤ w * (w ^ k * Y'.trace.re * ∑ x, ‖ψ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (ih S' (fun t ht => hS t (Finset.mem_of_mem_erase ht)) hY'_psd hS'_card) hw
      _ = w ^ (k + 1) * Y.trace.re * ∑ x, ‖ψ x‖ ^ 2 := by
          rw [LAppExceptionalAAux.ptraceAt_trace hs Y, pow_succ]
          ring

/-- **Chronological testing** (`[L9]`(3)).  On slots `S` whose label fields have a fresh leg
with weight `w` (`EffectLE`), a tensor product `⊗_{s ∈ S} Y s` of tests `Y s ⪰ 0` has
expectation at most `w ^ |S| Π_s Tr (Y s) ‖ψ‖²` (for `Y s = |φ⟩⟨φ|`, `‖φ‖ = 1`, `w = 1/n`:
at most `n ^ (-|S|)`). -/
theorem product_marginal_le (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {W : Type} [Fintype W]
    [DecidableEq W] (g : Fin P.L → TC.Lens (LA ⊕ LB) W) (hg : ∀ s, (g s).Lawful) {w : ℝ}
    (hw : 0 ≤ w) (S : Finset (Fin P.L))
    (hS : ∀ s ∈ S, EffectLE (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) (g s) w)
    (Y : Fin P.L → CMatrix W) (hY : ∀ s ∈ S, (Y s).PosSemidef) (ψ : In × R → ℂ) :
    finalExp P VA VB ψ (((slotFamily R g hg).lensOn S).op (piKron fun s : S => Y s)) ≤
      w ^ S.card * (∏ s ∈ S, (Y s).trace.re) * ∑ x, ‖ψ x‖ ^ 2 := by
  induction hn : S.card generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hn
    subst hSe
    have hpi : piKron (fun s : (∅ : Finset (Fin P.L)) => Y s) = 1 := by
      ext f₁ f₂
      have heq : f₁ = f₂ := funext fun i => (Finset.notMem_empty i.1 i.2).elim
      rw [piKron_apply, Matrix.one_apply, if_pos heq]
      exact Finset.prod_eq_one fun i _ => (Finset.notMem_empty i.1 i.2).elim
    have hop : ((slotFamily R g hg).lensOn ∅).op 1 = (1 : CMatrix _) := by
      ext q q'
      let e0 : (∅ : Finset (Fin P.L)) → W := fun i => (Finset.notMem_empty i.1 i.2).elim
      have hget : ∀ a : R × TC.Env P.L (LA ⊕ LB), ((slotFamily R g hg).lensOn ∅).get a = some e0 :=
        fun a => (slotFamily R g hg).lensOn_get_eq_some_iff.mpr fun i =>
          (Finset.notMem_empty i.1 i.2).elim
      have hset : ∀ (a : R × TC.Env P.L (LA ⊕ LB)) (f : (∅ : Finset (Fin P.L)) → W),
          ((slotFamily R g hg).lensOn ∅).set a f = a := fun a f => by
        simp [SiteFamily.lensOn, SiteFamily.writeOn]
      rw [TC.Lens.op_apply, TC.Lens.link_of_get (hget q) (hget q'), hset]
      by_cases hqq : q = q' <;> simp [hqq, Matrix.one_apply]
    rw [hpi, hop, finalExp_one P VA VB hA hB]
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let s : Fin P.L := S.max' hne
    have hs : s ∈ S := Finset.max'_mem S hne
    let S' : Finset (Fin P.L) := S.erase s
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hs, hn]; rfl
    have hS'_lt : ∀ t ∈ S', (t : ℕ) < (s : ℕ) := fun t ht => by
      have hle : t ≤ s := Finset.le_max' S t (Finset.mem_of_mem_erase ht)
      have hne' : t ≠ s := Finset.ne_of_mem_erase ht
      exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne' (Fin.ext h))
    have hS_lt : ∀ t ∈ S, (t : ℕ) < (s : ℕ) + 1 := fun t ht =>
      Nat.lt_succ_of_le (Fin.le_def.mp (Finset.le_max' S t ht))
    let F := slotFamily R g hg
    let X : CMatrix (R × TC.Env P.L (LA ⊕ LB)) := (F.lensOn S).op (piKron fun t : S => Y t)
    have hX_supp : LC.SuppLT ((s : ℕ) + 1) X := LAppExceptionalAAux.suppLT_lens_op g hg hS_lt _
    let Z : CMatrix (R × TC.Env P.L (LA ⊕ LB)) := (F.lensOn S').op (piKron fun t : S' => Y t)
    have hZ_supp : LC.SuppLT (s : ℕ) Z := LAppExceptionalAAux.suppLT_lens_op g hg hS'_lt _
    have hZ_psd : Z.PosSemidef :=
      LAppExceptionalAAux.lens_op_posSemidef (F.lensOn_lawful S')
        (LAppExceptionalAAux.piKron_posSemidef fun t : S' => hY t.1 (Finset.mem_of_mem_erase t.2))
    have hX_split : X = (F.lens s).op (Y s) * Z := by
      change (F.lensOn S).op (piKron fun t : S => Y t) = _
      rw [LAppExceptionalAAux.lensOn_op_insert F hs _]
      have hmat : (piKron fun t : S => Y t).submatrix (LAppExceptionalAAux.insertEquiv hs)
          (LAppExceptionalAAux.insertEquiv hs) = Y s ⊗ₖ piKron (fun t : S' => Y t) := by
        ext ⟨w₁, f₁⟩ ⟨w₂, f₂⟩
        simp only [Matrix.submatrix_apply, piKron_apply, Matrix.kronecker_apply,
          LAppExceptionalAAux.insertEquiv, Equiv.coe_fn_mk]
        rw [Finset.univ_eq_attach, ← Finset.mul_prod_erase S.attach _ (Finset.mem_attach S ⟨s, hs⟩)]
        congr 1
        · simp [LAppExceptionalAAux.insertFn]
        · refine Finset.prod_bij (fun t ht => ⟨t.1, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp ht).1 (Subtype.ext h), t.2⟩⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
          · intro b _; exact ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
              Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase b.2 (congrArg Subtype.val h),
                Finset.mem_attach S _⟩, Subtype.ext rfl⟩
          · intro t ht
            have hne' : t.1 ≠ s := fun h => (Finset.mem_erase.mp ht).1 (Subtype.ext h)
            simp [LAppExceptionalAAux.insertFn, hne']
      rw [hmat]
      exact TC.Lens.op_pair_kronecker (F.lawful s) (F.lensOn_lawful S')
        (F.lensOn_indep_of fun t ht => F.indep t s (Finset.ne_of_mem_erase ht)).symm _ _
    let hvec := LC.history P VA VB ψ (s : ℕ)
    have hblank : LC.blankProj P R LA LB s *ᵥ hvec = hvec :=
      LC.blankProj_mulVec_history P VA VB ψ le_rfl
    let M := labelEffect (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s) ((g s).op (Y s))
    obtain ⟨htr_eq, htr_nn⟩ := LAppExceptionalAAux.trace_eq_ofReal_re_of_posSemidef (hY s hs)
    have hM_le : M ≤ ((w * (Y s).trace.re : ℝ) : ℂ) • (1 : CMatrix (Fin D)) := by
      have := hS s hs (Y s) (hY s hs)
      rwa [htr_eq, ← Complex.ofReal_mul] at this
    have hstep_eq : finalExp P VA VB ψ X =
        (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P M * LC.liftRun P Z) *ᵥ hvec)).re := by
      unfold finalExp
      rw [LC.cancel_backwards_final P VA VB hA hB hX_supp ψ ψ,
        LC.history_succ P VA VB ψ s.isLt]
      have hmid : star (LC.midOp P R LA LB s *ᵥ (LC.slotOp P R VA VB s *ᵥ hvec)) ⬝ᵥ
            (LC.liftRun P X *ᵥ (LC.midOp P R LA LB s *ᵥ (LC.slotOp P R VA VB s *ᵥ hvec))) =
          star hvec ⬝ᵥ (((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P X * LC.slotOp P R VA VB s) *ᵥ
            hvec) := by
        rw [LAppExceptionalAAux.inner_mulVec_conj, LC.conjTranspose_midOp_mul_liftRun_mul_midOp,
          LAppExceptionalAAux.inner_mulVec_conj]
      rw [hmid, hX_split, LC.liftRun_mul,
        ← Matrix.mul_assoc (LC.slotOp P R VA VB s)ᴴ (LC.liftRun P ((F.lens s).op (Y s))),
        Matrix.mul_assoc ((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P ((F.lens s).op (Y s))),
        LC.liftRun_mul_slotOp P VA VB hZ_supp le_rfl,
        ← Matrix.mul_assoc ((LC.slotOp P R VA VB s)ᴴ * LC.liftRun P ((F.lens s).op (Y s))),
        show (F.lens s).op (Y s) = (TC.Lens.pi s (g s).option).snd.op (Y s) from rfl,
        LAppExceptionalAAux.slotOp_adj_mul_liftRun_lens_mul_slotOp P VA VB s (g s) (Y s),
        Matrix.mul_assoc, ← LC.liftRun_mul_blankProj P hZ_supp le_rfl, ← Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, hblank]
    rw [hstep_eq]
    calc (star hvec ⬝ᵥ ((LAppExceptionalAAux.dataLift P M * LC.liftRun P Z) *ᵥ hvec)).re
        ≤ (w * (Y s).trace.re) * (star hvec ⬝ᵥ (LC.liftRun P Z *ᵥ hvec)).re :=
          LAppExceptionalAAux.dataLift_mul_liftRun_re_le P hM_le hZ_psd hvec
      _ = (w * (Y s).trace.re) * finalExp P VA VB ψ Z := by
          rw [finalExp, LC.cancel_backwards_final P VA VB hA hB hZ_supp ψ ψ]
      _ ≤ (w * (Y s).trace.re) * (w ^ k * (∏ t ∈ S', (Y t).trace.re) * ∑ x, ‖ψ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (ih S' (fun t ht => hS t (Finset.mem_of_mem_erase ht))
              (fun t ht => hY t (Finset.mem_of_mem_erase ht)) hS'_card)
            (mul_nonneg hw htr_nn)
      _ = w ^ (k + 1) * (∏ t ∈ S, (Y t).trace.re) * ∑ x, ‖ψ x‖ ^ 2 := by
          rw [← Finset.mul_prod_erase S (fun t => (Y t).trace.re) hs, pow_succ]
          ring

end Final

end

end Indefinite.LApp
