import Indefinite.LAppPortBoundA

/-!
# The port-based-teleportation bounds `eq:portbound` (`LAppPortBound`)

Tier C module `LAppPortBound` (row `LAppPortBound` of Tier C outline, Part 5.6, wave W2):
the `Prop`s `PortBound` and `PortBoundTwoSided` (master plan Part 3.5; external results X1 and X2
of Part 6) and `ContentBound`, with `portBound_of_contentBound`. The first part `LAppPortBoundA`
(the one-hole space, its sites and sectors, field maps, the transposition sum `holeT`) is imported
and re-exported; consumers import only this file.

**Paper.** Appendix C (`locations.tex`), subsection `app:port`, inequality `eq:portbound`: for a
center of dimension `h` and `V = (V_i)_i` inserting a normalized Bell pair on the center and the
missing partner `i`, on sectors where the remaining sites have first row at most `a` (and first
column at most `a'`), `‖V‖² ≤ 1 + a/h` and `‖V†V − I‖ ≤ max(a, a')/h` (Christandl et al.,
Lemmas 3.6–3.7). The sketch there: an off-diagonal block of `V†V` relabels the hole with factor
`1/h`, so `h(V†V − I)` is the sum of the transpositions moving the missing position, and on each
irreducible component it acts by the content of the box added by branching. Deletion cannot
increase the first row, so the first bound also applies to `VV†` on the full-list sectors. Uses:
subsection `app:sequences` (a change is a contraction followed by an insertion, a sum over
positions costs the product of the two insertion norms; the fixed-error middle factor) and
Appendix D (`weights.tex`, `eq:leg`, which applies `eq:portbound` in dimension `rn`).

**Plan.** lower-bound appendix outline: `[L6]` (statement, companions (a)–(c)), Def B.5, `[L15]`
(compression; step (5): the bound for an arbitrary subspace `W ⊆ ℂ^h` of each site, `h := dim W`),
`[X2]`, E1 (Part 3: the content argument and the elementary case `a = 1`), §5.1 entry
`LAppPortBound`. Tier C outline: Part 3.5 (row `PortBound`, `PortBoundTwoSided`), Part 5.6
(row `LAppPortBound`), Part 5.7 (`lemma9TwoList_of_portBound`), Part 5.9 (`LAppFixedMiddle`,
`LAppFixedBound`), Part 5.11 (`PBTOneHole`, `PBTPortBound`, `PBTTwoSided`, `PBTAntisym`), Part 6
(X1, X2), R20.

## Names (plan → Lean)

| plan | here |
|---|---|
| `holeSpace h k` = `⊕_i (ℂ^h)^{⊗([k]∖{i})}` | `EuclideanSpace ℂ (HoleIdx ι V)` (`ι = Fin k`, `V = Fin h`); next to other registers `EuclideanSpace ℂ (HoleIdx ι V × E)` |
| `holeSector a` = `⊕_i 𝒢_a([k]∖{i})` | `holeSector ι V false a`; `holeSectorE ι V E false a` |
| first column `≤ a'` (`𝒢'_{a'}`) | `holeSector ι V true a'`; `holeSectorE ι V E true a'` |
| `insertV` (`V = (V_i)_i`) | `insertV ι V`; `insertVE ι V E = insertV ι V ⊗ₖ 1` |
| `T = h(V†V − I)` | `holeT ι V`; `insertV_gram`, `insertVE_gram` |
| full-list sectors (for `VV†`) | `fullSectorE ι V E t a` |
| `PortBound` | `PortBound = ∀ a, PortBoundAt a` |
| `PortBoundTwoSided` | `PortBoundTwoSided = ∀ a a', PortBoundTwoSidedAt a a'` |
| `ContentBound` | `ContentBound = ∀ a, ContentBoundAt a`; two-sided `ContentBoundTwoSided` |
| `portBound_of_contentBound` | same name; `portBoundTwoSided_of_contentBoundTwoSided` |

## Conventions

* The sites form an arbitrary finite type `ι`, the letters an arbitrary nonempty finite type `V`,
  and `h = Fintype.card V` (`[L15]` applies the bound to the letters of a subspace of each site).
  `E` is a spectator (other registers, or the sites outside a subspace), a Kronecker factor on
  which `insertVE` is the identity. The plan's `∀ h k` is the case `ι = Fin k`, `V = Fin h`,
  `E = Unit`.
* The `Prop`s quantify over types in `Type` with their instances. `[Nonempty V]` is part of every
  `Prop`: for `V` empty and a single site, `V†V − I = −I` while `max a a' / h = 0`.
* `PortBound` is the vector form `‖V ψ‖² ≤ (1 + a/h) ‖ψ‖²` on the row sector; `PortBoundTwoSided`
  is `‖(V†V − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖` on the intersection of the row and column sectors. The
  operator forms are corollaries, with the L2 operator norm (`open scoped
  Matrix.Norms.L2Operator`, the convention of `TCOpNorm`) and Loewner bounds with complex scalars
  `((c : ℝ) : ℂ) • P`.
* `ContentBound` is the form proved by the PBT track: `re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²` on the row sector,
  without spectator (the eigenvalues of `T` there are contents of addable boxes, at most
  `α₁ ≤ a`). `ContentBoundTwoSided`: `‖T ψ‖ ≤ max(a, a') ‖ψ‖` (the contents lie in
  `[−ℓ(α), α₁] ⊆ [−a', a]`). `contentBoundAt_of_fin` and `contentBoundTwoSidedAt_of_fin` reduce
  both to the sites `Fin k`.

## Main statements

* `insertV_gram` (`[Nonempty V]`): `Vᴴ V = 1 + h⁻¹ • T`; `insertVE_gram` next to a spectator.
* `insertVE_mapsTo` (`[L6b]`, insertion: the one-hole `𝒢_a` into the full-list `𝒢_{a+1}`) and
  `insertVE_conjTranspose_mapsTo` (deletion: the full-list `𝒢_a` into the one-hole `𝒢_a`).
* The `Prop`s `ContentBoundAt`, `ContentBound`, `ContentBoundTwoSidedAt`, `ContentBoundTwoSided`,
  `PortBoundAt`, `PortBound`, `PortBoundTwoSidedAt`, `PortBoundTwoSided`; the reductions
  `contentBoundAt_of_fin`, `contentBoundTwoSidedAt_of_fin`; the bridges
  `portBoundAt_of_contentBoundAt`, `portBound_of_contentBound`,
  `portBoundTwoSidedAt_of_contentBoundTwoSidedAt`, `portBoundTwoSided_of_contentBoundTwoSided`.
* Forms for the consumers: `PortBoundAt.norm_mul_sectorProj_le` (`‖V P_a‖ ≤ √(1 + a/h)`),
  `PortBoundAt.sectorProj_mul_gram_mul_sectorProj_le` (`P_a V†V P_a ⪯ (1 + a/h) P_a`),
  `PortBoundAt.norm_conjTranspose_sq_le` and `PortBoundAt.norm_conjTranspose_mul_sectorProj_le`
  (`V†` on the full-list sectors), `PortBoundTwoSidedAt.norm_gram_sub_one_mul_le`
  (`‖(V†V − I) P_a P'_{a'}‖ ≤ max(a, a')/h`; the two projections commute by
  `sectorProj_commute_nested`).

## Use by the consumers

* `PBTOneHole`, `PBTPortBound`, `PBTTwoSided`: identify `HoleIdx (Fin k) V` with the induced
  module and `holeT` with right multiplication by `X_k`; prove `contentBound : ContentBound`
  (through `contentBoundAt_of_fin`), then `portBound := portBound_of_contentBound contentBound`, and
  `portBoundTwoSided` through `portBoundTwoSided_of_contentBoundTwoSided`. `PBTAntisym` (smoke
  test): `ContentBoundAt 1` or `PortBoundAt 1`.
* `LAppLeg` (`[L15]`): after compressing the center leg, split the partners by membership in the
  (conjugate) subspace `W` of each site; for each pattern `U` of `W`-sites apply `PortBoundAt a`
  with `ι = U`, `V` the letters of `W` (dimension `rn`) and `E` the other sites and registers. The
  pattern blocks are identified with `insertVE` by field maps (`SiteFamily.IsFieldMap` with `w`
  the inclusion of `W`, `SiteFamily.comap` to the sites of `U`, `sector_mono`).
* `LAppChangeOps`, `LAppFirstTerm`, `LAppDyadic`, `LAppLemma9` (`lemma9TwoList_of_portBound`):
  `PortBoundAt.norm_mul_sectorProj_le` for `V_P`, `PortBoundAt.norm_conjTranspose_mul_sectorProj_le`
  for `V_C†`, after identifying the register-level insertions with `insertVE`.
* `LAppFixedMiddle` (`[X2]`), `LAppFixedBound`: `PortBoundTwoSidedAt.norm_gram_sub_one_mul_le`.

## Proof routes

* `insertV_gram`: entrywise, `(Vᴴ V) c d = ∑_{(c₀, x)} conj (V (c₀, x) c) * V (c₀, x) d`; split
  `x` at the hole (`Equiv.piSplitAt`). If `c.1 = d.1`, a term needs `x` to agree with `c.2` and
  `d.2` off the hole and `c₀ = x c.1`: `h` terms `h⁻¹` when `c = d`, none otherwise. If
  `c.1 ≠ d.1`, at most one `x` (equal to `c.2` off `c.1`, to `d.2` off `d.1`, with
  `x c.1 = x d.1 = c₀`) contributes, exactly when the condition of `holeT` holds
  (`Fintype.sum_eq_single`); `(√h)⁻¹ (√h)⁻¹ = h⁻¹` (`Real.mul_self_sqrt`).
* `insertVE_mapsTo`: `mem_sector_iff_forall`; for `|T| = a + 2` and the summand with hole `i`: if
  `i ∈ T`, absorb `Π_T = Π_T Π_{T∖i}` (`symProjAt_mul_symProjAt_of_subset`) and commute `Π_{T∖i}`
  past `V_i` (it acts on other sites); if `i ∉ T`, commute `Π_T` past `V_i` and absorb
  `Π_T = Π_T Π_S` for some `S ⊆ T` with `|S| = a + 1`. The commutations are entrywise
  (`tensor_symProjAt`); the spectator is inert (`holeSitesE_symProjAt`).
* `insertVE_conjTranspose_mapsTo`: `Π^{hole}_T Vᴴ = Π^{hole}_T Vᴴ Π^{full}_T` for every `T` (on the
  summand with hole `i ∈ T` both sides vanish; for `i ∉ T`, `Π_T` commutes with `V_i†`).
* `portBoundAt_of_contentBoundAt`: `‖Vψ‖² = re ⟪ψ, Vᴴ V ψ⟫` (`EuclideanSpace.inner_eq_star_dotProduct`,
  `Matrix.dotProduct_mulVec`), `insertVE_gram`, and the slices (`mem_holeSectorE_iff`):
  `re ⟪ψ, (T ⊗ 1) ψ⟫ = ∑_e re ⟪ψ_e, T ψ_e⟫ ≤ a ∑_e ‖ψ_e‖² = a ‖ψ‖²` (`EuclideanSpace.norm_sq_eq`,
  `Fintype.sum_prod_type`); divide by `h > 0`.
* `portBoundTwoSidedAt_of_contentBoundTwoSidedAt`: `Vᴴ V − 1 = (h⁻¹ • T) ⊗ 1`, so
  `‖(Vᴴ V − 1) ψ‖² = h⁻² ∑_e ‖T ψ_e‖²`, and every slice lies in both sectors.
* `contentBoundAt_of_fin`, `contentBoundTwoSidedAt_of_fin`: relabel by `e : ι ≃ Fin |ι|`
  (`Fintype.equivFin`). The induced bijection `HoleIdx ι V ≃ HoleIdx (Fin k) V` is a field map from
  `holeSites ι V` to `(holeSites (Fin k) V).comap e.toEmbedding` (`IsFieldMap.mapsTo_sector`,
  `comap_sector`, `Finset.map_univ_equiv`), preserves inner products (a permutation of the
  coordinates) and conjugates `holeT ι V` into `holeT (Fin k) V` (entrywise).
* `PortBoundAt.norm_mul_sectorProj_le`: `P_a v` lies in the sector (`range_sectorProj`) and
  `‖P_a v‖ ≤ ‖v‖` (Hermitian idempotent); conclude with `Matrix.l2_opNorm_def` and
  `ContinuousLinearMap.opNorm_le_bound`. `PortBoundAt.sectorProj_mul_gram_mul_sectorProj_le`: the
  quadratic form of the difference is `(1 + a/h) ‖P v‖² − ‖V P v‖² ≥ 0`, and the difference is
  Hermitian.
* `PortBoundAt.norm_conjTranspose_sq_le`: `φ = Vᴴψ` lies in the one-hole sector
  (`insertVE_conjTranspose_mapsTo`) and `‖φ‖² = re ⟪Vφ, ψ⟫ ≤ ‖Vφ‖ ‖ψ‖ ≤ √(1 + a/h) ‖φ‖ ‖ψ‖`.
* `PortBoundTwoSidedAt.norm_gram_sub_one_mul_le`: `P_a P'_{a'} v` lies in both sectors (the
  projections commute, `sectorProj_commute_nested`; `range_sectorProj`) and has norm `≤ ‖v‖`.
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

/-! ### The insertion map -/

section Insertion

variable (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The insertion `V = (V_i)_i`, `V_i ψ = |Φ_h⟩_{center, i} ⊗ ψ` with `|Φ_h⟩ = h^{-1/2} ∑_v |v, v⟩`
and `h = |V|`: the entry at `((c, x), ⟨i, y⟩)` is `h^{-1/2}` iff the center letter `c` is the
letter `x i` of the inserted partner and `x` agrees with `y` on the remaining sites, `0`
otherwise. -/
def insertV : Matrix (FullIdx ι V) (HoleIdx ι V) ℂ :=
  Matrix.of fun p c =>
    if p.1 = p.2 c.1 ∧ ∀ j : {j // j ≠ c.1}, p.2 j = c.2 j then
      ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹
    else 0

theorem insertV_apply (p : FullIdx ι V) (c : HoleIdx ι V) :
    insertV ι V p c =
      if p.1 = p.2 c.1 ∧ ∀ j : {j // j ≠ c.1}, p.2 j = c.2 j then
        ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹
      else 0 :=
  rfl

/-- The insertion next to a spectator `E`: `V ⊗ I_E`. -/
def insertVE (E : Type*) [DecidableEq E] : Matrix (FullIdx ι V × E) (HoleIdx ι V × E) ℂ :=
  insertV ι V ⊗ₖ (1 : Matrix E E ℂ)

section InsertionHelpers

private theorem star_inv_sqrt_mul_self (h : ℕ) :
    star (((Real.sqrt h : ℝ) : ℂ)⁻¹) * ((Real.sqrt h : ℝ) : ℂ)⁻¹ = (h : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg h)

private theorem kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (v : α × β → ℂ) (a : α) (b : β) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v) (a, b) = (A *ᵥ fun a' => v (a', b)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [Ne.symm hb']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem kronecker_sum_right {α β γ δ ε : Type*} [Fintype γ]
    (A : Matrix α β ℂ) (f : γ → Matrix δ ε ℂ) :
    A ⊗ₖ (∑ i : γ, f i) = ∑ i : γ, (A ⊗ₖ f i) := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sum_left {α β γ δ ε : Type*} [Fintype γ]
    (f : γ → Matrix α β ℂ) (B : Matrix δ ε ℂ) :
    (∑ i : γ, f i) ⊗ₖ B = ∑ i : γ, (f i ⊗ₖ B) := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem writeOn_get_of_not_mem {Ω ι V : Type*} [DecidableEq ι]
    (F : SiteFamily Ω ι V) (S : Finset ι) (g : S → V) (ω : Ω) {j : ι} (hj : j ∉ S) :
    (F.lens j).get (F.writeOn S g ω) = (F.lens j).get ω := by
  unfold SiteFamily.writeOn
  have haux : ∀ (l : List S), (∀ i ∈ l, i.1 ≠ j) →
      (F.lens j).get (l.foldr (fun (i : S) ω' => (F.lens i.1).set ω' (g i)) ω) =
        (F.lens j).get ω := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [List.foldr_cons]
      have hne : j ≠ i.1 := (hl i (List.mem_cons_self ..)).symm
      rw [(F.indep j i.1 hne).get_left_set_right]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  exact haux S.attach.toList fun i _ hi => hj (hi ▸ i.2)

private theorem writeOn_get_of_mem {Ω ι V : Type*} [DecidableEq ι]
    (F : SiteFamily Ω ι V) (S : Finset ι) (g : S → V) (ω : Ω) (s : S) :
    (F.lens s.1).get (F.writeOn S g ω) = ((F.lens s.1).get ω).map fun _ => g s := by
  unfold SiteFamily.writeOn
  have hnot : ∀ (l : List S), (∀ i ∈ l, i.1 ≠ s.1) →
      (F.lens s.1).get (l.foldr (fun (i : S) ω' => (F.lens i.1).set ω' (g i)) ω) =
        (F.lens s.1).get ω := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [List.foldr_cons]
      rw [(F.indep s.1 i.1 (hl i (List.mem_cons_self ..)).symm).get_left_set_right]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  have haux : ∀ (l : List S), l.Nodup → s ∈ l →
      (F.lens s.1).get (l.foldr (fun (i : S) ω' => (F.lens i.1).set ω' (g i)) ω) =
        ((F.lens s.1).get ω).map fun _ => g s := by
    intro l hnd hs
    induction l with
    | nil => cases hs
    | cons i tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · rw [(F.lawful s.1).get_set, hnot tl fun q hq hqs => hnd.1 (by
          have : q = s := Subtype.ext hqs
          rwa [← this])]
      · have hne : s.1 ≠ i.1 := fun h => hnd.1 (by
          have : s = i := Subtype.ext h
          rwa [← this])
        rw [(F.indep s.1 i.1 hne).get_left_set_right]
        exact ih hnd.2 hmem
  exact haux S.attach.toList (Finset.nodup_toList S.attach)
    (Finset.mem_toList.mpr (Finset.mem_attach S s))

private theorem fullSitesE_symProjAt {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (E : Type*) [Fintype E] [DecidableEq E]
    (t : Bool) (T : Finset ι) :
    (fullSitesE ι V E).symProjAt t T =
      ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).symProjAt t T) ⊗ₖ (1 : Matrix E E ℂ) := by
  let fullSites : SiteFamily (FullIdx ι V) ι V :=
    { lens := fun j => ((SiteFamily.tensor ι V).lens j).snd (α := V)
      lawful := fun j => ((SiteFamily.tensor ι V).lawful j).snd
      indep := fun i j h => ((SiteFamily.tensor ι V).indep i j h).snd }
  have hlens₁ : (fullSitesE ι V E).lensOn T = (fullSites.lensOn T).fst (β := E) := by
    have hwrite : ∀ (l : List T) (p : FullIdx ι V) (e : E) (g : T → V),
        l.foldr (fun (i : T) q => ((fullSitesE ι V E).lens i).set q (g i)) (p, e) =
          (l.foldr (fun (i : T) p' => (fullSites.lens i).set p' (g i)) p, e) := by
      intro l p e g
      induction l generalizing p with
      | nil => rfl
      | cons i tl ih =>
        simp only [List.foldr_cons, ih]
        rfl
    have hget : ((fullSitesE ι V E).lensOn T).get = ((fullSites.lensOn T).fst (β := E)).get := by
      funext ⟨p, e⟩; rfl
    have hset : ((fullSitesE ι V E).lensOn T).set = ((fullSites.lensOn T).fst (β := E)).set := by
      funext ⟨p, e⟩ g
      simp only [SiteFamily.lensOn, TC.Lens.fst, SiteFamily.writeOn]
      by_cases hp : ∀ i : T, ((fullSites.lens i.1).get p).isSome
      · have hpE : ∀ i : T, (((fullSitesE ι V E).lens i.1).get (p, e)).isSome := hp
        rw [if_pos hpE, if_pos hp]
        exact hwrite T.attach.toList p e g
      · have hpE : ¬ ∀ i : T, (((fullSitesE ι V E).lens i.1).get (p, e)).isSome := hp
        rw [if_neg hpE, if_neg hp]
    cases h1 : (fullSitesE ι V E).lensOn T
    cases h2 : (fullSites.lensOn T).fst (β := E)
    rw [h1, h2] at hget hset
    cases hget; cases hset; rfl
  have hlens₂ : fullSites.lensOn T = ((SiteFamily.tensor ι V).lensOn T).snd (α := V) := by
    have hwrite : ∀ (l : List T) (v : V) (x : ι → V) (g : T → V),
        l.foldr (fun (i : T) p => (fullSites.lens i).set p (g i)) (v, x) =
          (v, l.foldr (fun (i : T) x' => ((SiteFamily.tensor ι V).lens i).set x' (g i)) x) := by
      intro l v x g
      induction l generalizing x with
      | nil => rfl
      | cons i tl ih =>
        simp only [List.foldr_cons, ih]
        rfl
    have hget : (fullSites.lensOn T).get = (((SiteFamily.tensor ι V).lensOn T).snd (α := V)).get := by
      funext ⟨v, x⟩; rfl
    have hset : (fullSites.lensOn T).set = (((SiteFamily.tensor ι V).lensOn T).snd (α := V)).set := by
      funext ⟨v, x⟩ g
      simp only [SiteFamily.lensOn, TC.Lens.snd, SiteFamily.writeOn]
      by_cases hp : ∀ i : T, (((SiteFamily.tensor ι V).lens i.1).get x).isSome
      · have hpF : ∀ i : T, ((fullSites.lens i.1).get (v, x)).isSome := hp
        rw [if_pos hpF, if_pos hp]
        exact hwrite T.attach.toList v x g
      · have hpF : ¬ ∀ i : T, ((fullSites.lens i.1).get (v, x)).isSome := hp
        rw [if_neg hpF, if_neg hp]
    cases h1 : fullSites.lensOn T
    cases h2 : ((SiteFamily.tensor ι V).lensOn T).snd (α := V)
    rw [h1, h2] at hget hset
    cases hget; cases hset; rfl
  rw [SiteFamily.symProjAt, SiteFamily.symProjAt, hlens₁, TC.Lens.op_fst, hlens₂, TC.Lens.op_snd]

private def insertVi (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (i : ι) : Matrix (FullIdx ι V) (HoleIdx ι V) ℂ :=
  Matrix.of fun p c => if c.1 = i then insertV ι V p c else 0

private theorem holeSites_permAt_apply {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (S : Finset ι) (σ : Equiv.Perm S)
    (c d : HoleIdx ι V) (hc : c.1 ∉ S) :
    (holeSites ι V).permAt S σ c d =
      if hcd : c.1 = d.1 then
        if ∀ l : {l : ι // l ≠ c.1},
            c.2 ⟨Equiv.Perm.ofSubtype σ l.1, fun h => l.2 (by
              have hinv : ((Equiv.Perm.ofSubtype σ)⁻¹ : Equiv.Perm ι) c.1 = c.1 :=
                Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem σ hc).symm
              have := congrArg ((Equiv.Perm.ofSubtype σ)⁻¹ : Equiv.Perm ι) h
              simpa [hinv] using this)⟩ =
              d.2 ⟨l.1, hcd ▸ l.2⟩
        then 1 else 0
      else 0 := by
  let σ' : Equiv.Perm ι := Equiv.Perm.ofSubtype σ
  have hσc : σ' c.1 = c.1 := Equiv.Perm.ofSubtype_apply_of_not_mem σ hc
  have hσne : ∀ l : {l : ι // l ≠ c.1}, σ' l.1 ≠ c.1 := fun l h =>
    l.2 (σ'.injective (h.trans hσc.symm))
  have hget : ∀ (c' : HoleIdx ι V) (hc' : c'.1 ∉ S),
      ((holeSites ι V).lensOn S).get c' =
        some (fun s : S => c'.2 ⟨s.1, fun h => hc' (h ▸ s.2)⟩) := by
    intro c' hc'
    rw [SiteFamily.lensOn_get_eq_some_iff]
    intro s
    have hne : s.1 ≠ c'.1 := fun h => hc' (h ▸ s.2)
    simp [holeSites_lens, holeLens_get, hne]
  have hset : ∀ (g : S → V),
      ((holeSites ι V).lensOn S).set c g =
        ⟨c.1, fun l => if hl : l.1 ∈ S then g ⟨l.1, hl⟩ else c.2 l⟩ := by
    intro g
    have hpres : ∀ s : S, (((holeSites ι V).lens s.1).get c).isSome := fun s => by
      have hne : s.1 ≠ c.1 := fun h => hc (h ▸ s.2)
      simp [holeSites_lens, holeLens_get, hne]
    simp only [SiteFamily.lensOn, if_pos hpres]
    have hc'1 : ((holeSites ι V).writeOn S g c).1 = c.1 := by
      have hnone := writeOn_get_of_not_mem (holeSites ι V) S g c hc
      simp only [holeSites_lens, holeLens_get, dite_true] at hnone
      by_contra hne
      simp only [Ne.symm hne, dite_false, reduceCtorEq] at hnone
    cases hwr : (holeSites ι V).writeOn S g c with
    | mk i' y' =>
      rw [hwr] at hc'1
      dsimp only at hc'1
      subst hc'1
      congr 1
      funext l
      by_cases hl : l.1 ∈ S
      · have hg := writeOn_get_of_mem (holeSites ι V) S g c ⟨l.1, hl⟩
        rw [hwr] at hg
        simp only [holeSites_lens, holeLens_get, l.2, dite_false, Option.map_some,
          Option.some.injEq] at hg
        simp [hl, hg]
      · have hg := writeOn_get_of_not_mem (holeSites ι V) S g c hl
        rw [hwr] at hg
        simp only [holeSites_lens, holeLens_get, l.2, dite_false, Option.some.injEq] at hg
        simp [hl, hg]
  rw [SiteFamily.permAt, TC.Lens.op_apply]
  by_cases h : c.1 = d.1
  · rw [dif_pos h]
    have hd : d.1 ∉ S := by rwa [← h]
    rw [TC.Lens.link_of_get (hget c hc) (hget d hd), hset]
    have hset_iff : (⟨c.1, fun l => if hl : l.1 ∈ S then d.2 ⟨l.1, fun h0 => hd (h0 ▸ hl)⟩ else c.2 l⟩ :
        HoleIdx ι V) = d ↔ ∀ l : {l : ι // l ≠ c.1}, l.1 ∉ S → c.2 l = d.2 ⟨l.1, h ▸ l.2⟩ := by
      cases c with
      | mk i y =>
        cases d with
        | mk j z =>
          dsimp only at h ⊢
          subst h
          constructor
          · intro heq l hl
            have := congrFun (eq_of_heq (Sigma.mk.inj heq).2) l
            simpa [hl] using this
          · intro hall
            congr 1
            funext l
            by_cases hl : l.1 ∈ S
            · simp [hl]
            · simp [hl, hall l hl]
    by_cases hcond : ∀ l : {l : ι // l ≠ c.1}, c.2 ⟨σ' l.1, hσne l⟩ = d.2 ⟨l.1, h ▸ l.2⟩
    · have hoff : ∀ l : {l : ι // l ≠ c.1}, l.1 ∉ S → c.2 l = d.2 ⟨l.1, h ▸ l.2⟩ := by
        intro l hl
        have := hcond l
        have hfix : (⟨σ' l.1, hσne l⟩ : {l : ι // l ≠ c.1}) = l :=
          Subtype.ext (Equiv.Perm.ofSubtype_apply_of_not_mem σ hl)
        rwa [hfix] at this
      rw [if_pos (hset_iff.mpr hoff), Option.elim_some, if_pos hcond,
        SiteFamily.wordMat_apply, if_pos]
      funext s
      have hne : s.1 ≠ c.1 := fun h0 => hc (h0 ▸ s.2)
      have := hcond ⟨s.1, hne⟩
      simpa [σ', Equiv.Perm.ofSubtype_apply_of_mem σ s.2] using this
    · rw [if_neg hcond]
      by_cases hset_eq : (⟨c.1, fun l => if hl : l.1 ∈ S then d.2 ⟨l.1, fun h0 => hd (h0 ▸ hl)⟩ else c.2 l⟩ :
          HoleIdx ι V) = d
      · rw [if_pos hset_eq, Option.elim_some, SiteFamily.wordMat_apply, if_neg]
        intro hw
        apply hcond
        intro l
        by_cases hl : l.1 ∈ S
        · have := congrFun hw ⟨l.1, hl⟩
          simpa [σ', Equiv.Perm.ofSubtype_apply_of_mem σ hl] using this
        · have hfix : (⟨σ' l.1, hσne l⟩ : {l : ι // l ≠ c.1}) = l :=
            Subtype.ext (Equiv.Perm.ofSubtype_apply_of_not_mem σ hl)
          rw [hfix]
          exact hset_iff.mp hset_eq l hl
      · rw [if_neg hset_eq, Option.elim_none]
  · rw [dif_neg h]
    have hnone : ((holeSites ι V).lensOn S).link c d = none := by
      cases hl : ((holeSites ι V).lensOn S).link c d with
      | none => rfl
      | some p =>
        obtain ⟨_, hs⟩ := (TC.Lens.link_eq_some_iff ((holeSites ι V).lensOn_lawful S)).mp hl
        rw [hset] at hs
        exact absurd (congrArg Sigma.fst hs) h
    rw [hnone, Option.elim_none]

private theorem holeSites_permAt_apply_ne_hole {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (S : Finset ι) (σ : Equiv.Perm S)
    (c d : HoleIdx ι V) (hcd : c.1 ≠ d.1) :
    (holeSites ι V).permAt S σ c d = 0 := by
  rw [SiteFamily.permAt, TC.Lens.op_apply]
  cases hl : ((holeSites ι V).lensOn S).link c d with
  | none => rfl
  | some p =>
    obtain ⟨_, hs⟩ := (TC.Lens.link_eq_some_iff ((holeSites ι V).lensOn_lawful S)).mp hl
    have hfst : (((holeSites ι V).lensOn S).set c p.2).1 = c.1 := by
      by_cases hp : ∀ s : S, (((holeSites ι V).lens s.1).get c).isSome
      · have hc : c.1 ∉ S := fun hmem => by
          have := hp ⟨c.1, hmem⟩
          simp [holeSites_lens, holeLens_get] at this
        simp only [SiteFamily.lensOn, if_pos hp]
        have hnone := writeOn_get_of_not_mem (holeSites ι V) S p.2 c hc
        simp only [holeSites_lens, holeLens_get, dite_true] at hnone
        by_contra hne
        simp [Ne.symm hne] at hnone
      · simp only [SiteFamily.lensOn, if_neg hp]
    rw [hs] at hfst
    exact absurd hfst.symm hcd

private theorem insertVi_intertwines_symProjAt {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (i : ι) (t : Bool) {S : Finset ι} (hi : i ∉ S) :
    ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).symProjAt t S) * insertVi ι V i =
      insertVi ι V i * (holeSites ι V).symProjAt t S := by
  have hperm : ∀ σ : Equiv.Perm S,
      (((1 : Matrix V V ℂ) ⊗ₖ SiteFamily.wordMat (Equiv.Perm.ofSubtype σ)) :
          Matrix (FullIdx ι V) (FullIdx ι V) ℂ) * insertVi ι V i =
        insertVi ι V i * (holeSites ι V).permAt S σ := by
    intro σ
    set σ' : Equiv.Perm ι := Equiv.Perm.ofSubtype σ
    have hσi : σ' i = i := Equiv.Perm.ofSubtype_apply_of_not_mem σ hi
    ext ⟨v, x⟩ d
    by_cases hdi : d.1 = i
    · have hlhs : ((((1 : Matrix V V ℂ) ⊗ₖ SiteFamily.wordMat σ') :
            Matrix (FullIdx ι V) (FullIdx ι V) ℂ) * insertVi ι V i) (v, x) d =
          insertVi ι V i (v, x ∘ σ') d := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single (x ∘ σ')]
          · simp [SiteFamily.wordMat_apply]
          · intro x' _ hx'
            simp [SiteFamily.wordMat_apply, Ne.symm hx']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun x' _ => ?_
          simp [Ne.symm hv']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hcond : (v = x i ∧ ∀ l : {l : ι // l ≠ i}, x (σ' l.1) = d.2 ⟨l.1, hdi.symm ▸ l.2⟩) ↔
          (v = (x ∘ σ') d.1 ∧ ∀ j : {j : ι // j ≠ d.1}, (x ∘ σ') j.1 = d.2 j) := by
        constructor
        · rintro ⟨hv, hall⟩
          refine ⟨by simp [Function.comp_apply, hdi, hσi, hv], fun j => ?_⟩
          exact hall ⟨j.1, hdi ▸ j.2⟩
        · rintro ⟨hv, hall⟩
          refine ⟨by simpa [Function.comp_apply, hdi, hσi] using hv, fun l => ?_⟩
          exact hall ⟨l.1, hdi.symm ▸ l.2⟩
      have hrhs : (insertVi ι V i * (holeSites ι V).permAt S σ) (v, x) d =
          if v = x i ∧ ∀ l : {l : ι // l ≠ i}, x (σ' l.1) = d.2 ⟨l.1, hdi.symm ▸ l.2⟩ then
            ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹
          else 0 := by
        let c₀ : HoleIdx ι V := ⟨i, fun l => x l.1⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single c₀]
        · rw [insertVi, Matrix.of_apply, if_pos rfl, insertV_apply,
            holeSites_permAt_apply S σ c₀ d hi, dif_pos hdi.symm]
          by_cases hv : v = x i
          · have hagree : ∀ j : {j : ι // j ≠ i}, x j.1 = c₀.2 j := fun _ => rfl
            rw [if_pos ⟨hv, hagree⟩]
            by_cases hall : ∀ l : {l : ι // l ≠ i}, x (σ' l.1) = d.2 ⟨l.1, hdi.symm ▸ l.2⟩
            · rw [if_pos hall, mul_one, if_pos ⟨hv, hall⟩]
            · rw [if_neg hall, mul_zero, if_neg (fun h => hall h.2)]
          · rw [if_neg (fun h => hv h.1), zero_mul, if_neg (fun h => hv h.1)]
        · intro c _ hc
          rw [insertVi, Matrix.of_apply]
          by_cases hci : c.1 = i
          · rw [if_pos hci, insertV_apply]
            by_cases hok : v = x c.1 ∧ ∀ j : {j : ι // j ≠ c.1}, x j.1 = c.2 j
            · exfalso; apply hc
              cases c with
              | mk j y =>
                dsimp only at hci hok
                subst hci
                congr 1; funext l; exact (hok.2 l).symm
            · rw [if_neg hok, zero_mul]
          · rw [if_neg hci, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hlhs, hrhs, insertVi, Matrix.of_apply, if_pos hdi, insertV_apply]
      by_cases h : v = x i ∧ ∀ l : {l : ι // l ≠ i}, x (σ' l.1) = d.2 ⟨l.1, hdi.symm ▸ l.2⟩
      · rw [if_pos (hcond.mp h), if_pos h]
      · rw [if_neg (mt hcond.mpr h), if_neg h]
    · have hlhs : ((((1 : Matrix V V ℂ) ⊗ₖ SiteFamily.wordMat σ') :
            Matrix (FullIdx ι V) (FullIdx ι V) ℂ) * insertVi ι V i) (v, x) d = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [insertVi, Matrix.of_apply, hdi]
      have hrhs : (insertVi ι V i * (holeSites ι V).permAt S σ) (v, x) d = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hci : c.1 = i
        · have hne : c.1 ≠ d.1 := by rw [hci]; exact Ne.symm hdi
          rw [holeSites_permAt_apply_ne_hole S σ c d hne, mul_zero]
        · simp [insertVi, Matrix.of_apply, hci]
      rw [hlhs, hrhs]
  rw [SiteFamily.tensor_symProjAt, SiteFamily.symProjAt_eq_sum]
  rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, kronecker_sum_right,
    Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, hperm σ]

private theorem holeSitesE_symProjAt_mul_insertViE_conj_of_mem {ι V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (E : Type*)
    [Fintype E] [DecidableEq E] (i : ι) (t : Bool) {T : Finset ι} (hi : i ∈ T) :
    (holeSitesE ι V E).symProjAt t T * (insertVi ι V i ⊗ₖ (1 : Matrix E E ℂ))ᴴ = 0 := by
  rw [holeSitesE_symProjAt, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h0 : (holeSites ι V).symProjAt t T * (insertVi ι V i)ᴴ = 0 := by
    ext c p
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hci : c.1 = i
    · have hnone : ((holeSites ι V).lensOn T).get c = none :=
        ((holeSites ι V).lensOn_get_eq_none_iff).mpr ⟨i, hi, by simp [holeSites_lens, holeLens_get, hci]⟩
      rw [SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hnone,
        Option.elim_none, zero_mul]
    · by_cases hqi : q.1 = i
      · have : (holeSites ι V).symProjAt t T c q = 0 := by
          rw [SiteFamily.symProjAt_eq_sum, Matrix.smul_apply, Matrix.sum_apply]
          rw [Finset.sum_eq_zero, smul_zero]
          intro σ _
          rw [Matrix.smul_apply, holeSites_permAt_apply_ne_hole T σ c q (by rw [hqi]; exact hci),
            smul_zero]
        rw [this, zero_mul]
      · simp [Matrix.conjTranspose_apply, insertVi, Matrix.of_apply, hqi]
  rw [h0, Matrix.zero_kronecker]

private theorem insertVE_eq_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (E : Type*) [DecidableEq E] :
    insertVE ι V E = ∑ i : ι, insertVi ι V i ⊗ₖ (1 : Matrix E E ℂ) := by
  rw [insertVE, ← kronecker_sum_left]
  congr 1
  ext p c
  rw [Matrix.sum_apply, Finset.sum_eq_single c.1]
  · simp [insertVi]
  · intro i _ hi
    simp [insertVi, Ne.symm hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end InsertionHelpers

/-- **Gram identity.** The diagonal blocks of `V†V` are the identity and an off-diagonal block
relabels the hole with factor `1/h`: `V†V = 1 + h⁻¹ T`. (`V` nonempty: for `V` empty and one
site, `V†V = 0`.) -/
theorem insertV_gram [Nonempty V] :
    (insertV ι V)ᴴ * insertV ι V = 1 + (Fintype.card V : ℂ)⁻¹ • holeT ι V := by
  have hh_ne : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext c d
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    holeT_apply]
  have hterm : ∀ p : FullIdx ι V,
      (insertV ι V)ᴴ c p * insertV ι V p d =
        if (p.1 = p.2 c.1 ∧ ∀ j : {j // j ≠ c.1}, p.2 j = c.2 j) ∧
            (p.1 = p.2 d.1 ∧ ∀ j : {j // j ≠ d.1}, p.2 j = d.2 j)
        then (Fintype.card V : ℂ)⁻¹ else 0 := by
    intro p
    rw [Matrix.conjTranspose_apply, insertV_apply, insertV_apply]
    by_cases h1 : p.1 = p.2 c.1 ∧ ∀ j : {j // j ≠ c.1}, p.2 j = c.2 j
    · by_cases h2 : p.1 = p.2 d.1 ∧ ∀ j : {j // j ≠ d.1}, p.2 j = d.2 j
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv_sqrt_mul_self]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
    · rw [if_neg h1, star_zero, zero_mul, if_neg (fun h => h1 h.1)]
  simp_rw [hterm]
  cases c with
  | mk i y =>
    cases d with
    | mk j z =>
      dsimp only
      by_cases hij : i = j
      · subst hij
        rw [dif_pos rfl, mul_zero, add_zero]
        by_cases hyz : y = z
        · subst hyz
          rw [if_pos rfl, Fintype.sum_prod_type]
          have hinner : ∀ v : V,
              (∑ x : ι → V,
                if (v = x i ∧ ∀ l : {l // l ≠ i}, x l = y l) ∧
                    (v = x i ∧ ∀ l : {l // l ≠ i}, x l = y l)
                then (Fintype.card V : ℂ)⁻¹ else 0) = (Fintype.card V : ℂ)⁻¹ := by
            intro v
            let x₀ : ι → V := fun l => if hl : l = i then v else y ⟨l, hl⟩
            rw [Finset.sum_eq_single x₀]
            · simp [x₀]
            · intro x _ hx
              refine if_neg fun hcond => hx (funext fun l => ?_)
              by_cases hl : l = i
              · subst hl; simp [x₀, hcond.1.1.symm]
              · simp [x₀, hl, hcond.1.2 ⟨l, hl⟩]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hh_ne]
        · have hne : (⟨i, y⟩ : HoleIdx ι V) ≠ ⟨i, z⟩ := fun h =>
            hyz (eq_of_heq (Sigma.mk.inj h).2)
          rw [if_neg hne]
          refine Finset.sum_eq_zero fun p _ => if_neg fun hcond => hyz (funext fun l => ?_)
          exact (hcond.1.2 l).symm.trans (hcond.2.2 l)
      · have hne : (⟨i, y⟩ : HoleIdx ι V) ≠ ⟨j, z⟩ := fun h => hij (Sigma.mk.inj h).1
        rw [if_neg hne, zero_add, dif_neg hij]
        by_cases hT : y ⟨j, Ne.symm hij⟩ = z ⟨i, hij⟩ ∧
            ∀ (l : ι) (hc : l ≠ i) (hd : l ≠ j), y ⟨l, hc⟩ = z ⟨l, hd⟩
        · rw [if_pos hT, mul_one]
          let v₀ : V := y ⟨j, Ne.symm hij⟩
          let x₀ : ι → V := fun l => if hl : l = i then v₀ else y ⟨l, hl⟩
          rw [Fintype.sum_eq_single (v₀, x₀)]
          · refine if_pos ⟨⟨by simp [x₀], fun l => by simp [x₀, l.2]⟩,
              ⟨by simp [x₀, Ne.symm hij, v₀], fun l => ?_⟩⟩
            by_cases hl : l.1 = i
            · simp only [x₀, hl, dite_true, v₀, hT.1]
              congr 1; exact Subtype.ext hl.symm
            · simp [x₀, hl, hT.2 l.1 hl l.2]
          · intro p hp
            refine if_neg fun hcond => hp ?_
            have hv : p.1 = v₀ := by
              rw [hcond.2.1, hcond.1.2 ⟨j, Ne.symm hij⟩]
            have hx : p.2 = x₀ := funext fun l => by
              by_cases hl : l = i
              · subst hl; simp [x₀, ← hcond.1.1, hv]
              · simp [x₀, hl, hcond.1.2 ⟨l, hl⟩]
            exact Prod.ext hv hx
        · rw [if_neg hT, mul_zero]
          refine Finset.sum_eq_zero fun p _ => if_neg fun hcond => hT ?_
          refine ⟨?_, fun l hc hd => ?_⟩
          · rw [← hcond.1.2 ⟨j, Ne.symm hij⟩, ← hcond.2.1, hcond.1.1, hcond.2.2 ⟨i, hij⟩]
          · rw [← hcond.1.2 ⟨l, hc⟩, hcond.2.2 ⟨l, hd⟩]

/-- The Gram identity next to a spectator. -/
theorem insertVE_gram [Nonempty V] (E : Type*) [Fintype E] [DecidableEq E] :
    (insertVE ι V E)ᴴ * insertVE ι V E =
      (1 + (Fintype.card V : ℂ)⁻¹ • holeT ι V) ⊗ₖ (1 : Matrix E E ℂ) := by
  rw [insertVE, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, insertV_gram]

/-- **`[L6b]`, insertion.** Inserting a Bell pair raises the first row (column) of the sites by
at most one: the one-hole sector `𝒢_a` is mapped into the full-list sector `𝒢_{a+1}`. -/
theorem insertVE_mapsTo (E : Type*) [Fintype E] [DecidableEq E] (t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (insertVE ι V E)) (holeSectorE ι V E t a)
      (fullSectorE ι V E t (a + 1)) := by
  intro ψ hψ
  rw [insertVE_eq_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hsub : ψ ∈ (holeSitesE ι V E).sector t a (Finset.univ.erase i) :=
    (holeSitesE ι V E).sector_mono t le_rfl (Finset.subset_univ _) hψ
  have hins : insert i (Finset.univ.erase i) = (Finset.univ : Finset ι) :=
    Finset.insert_erase (Finset.mem_univ i)
  have hm := (holeSitesE ι V E).insert_mapsTo_sector (fullSitesE ι V E) (t := t) (a := a)
    (sites := Finset.univ.erase i) i (X := insertVi ι V i ⊗ₖ (1 : Matrix E E ℂ))
    (fun T hT _ => by
      have hi : i ∉ T := fun hmem => (Finset.mem_erase.mp (hT hmem)).1 rfl
      rw [fullSitesE_symProjAt, holeSitesE_symProjAt, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        insertVi_intertwines_symProjAt i t hi]) hsub
  rwa [hins] at hm

/-- **Deletion.** Contracting a partner with the center does not increase the first row (column)
of the remaining sites: `V†` maps the full-list sector `𝒢_a` into the one-hole sector `𝒢_a`. -/
theorem insertVE_conjTranspose_mapsTo (E : Type*) [Fintype E] [DecidableEq E] (t : Bool)
    (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (insertVE ι V E)ᴴ) (fullSectorE ι V E t a)
      (holeSectorE ι V E t a) := by
  intro ψ hψ
  rw [insertVE_eq_sum, Matrix.conjTranspose_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [holeSectorE, SiteFamily.mem_sector_iff_forall]
  intro T _ hTc
  rw [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  by_cases hi : i ∈ T
  · rw [holeSitesE_symProjAt_mul_insertViE_conj_of_mem E i t hi, Matrix.zero_mulVec]
  · have hinter := congrArg Matrix.conjTranspose (insertVi_intertwines_symProjAt (V := V) i t hi)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (SiteFamily.tensor ι V).symProjAt_isHermitian t T |>.eq,
      (holeSites ι V).symProjAt_isHermitian t T |>.eq] at hinter
    have hinterE : (holeSitesE ι V E).symProjAt t T * (insertVi ι V i ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
        (insertVi ι V i ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (fullSitesE ι V E).symProjAt t T := by
      rw [holeSitesE_symProjAt, fullSitesE_symProjAt, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hinter]
    rw [hinterE, ← Matrix.mulVec_mulVec,
      (SiteFamily.mem_sector_iff_forall (fullSitesE ι V E) t a Finset.univ ψ).mp hψ
        T (Finset.subset_univ T) hTc,
      Matrix.mulVec_zero]

end Insertion

/-! ### The content bounds (proved by the PBT track) -/

/-- **Content bound at `a`.** On the one-hole sector `⊕_i 𝒢_a(ι ∖ {i})` (remaining sites of first
row at most `a`) the transposition sum `T = h(V†V − I)` is at most `a`:
`re ⟪ψ, T ψ⟫ ≤ a ‖ψ‖²`. (On the isotypic component of a shape `α` of the remaining sites, `T` is
right multiplication by the Jucys–Murphy element `X_k` on the induced module, with the contents of
the addable boxes of `α` as eigenvalues, at most `α₁ ≤ a`.) -/
def ContentBoundAt (a : ℕ) : Prop :=
  ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    (ψ : EuclideanSpace ℂ (HoleIdx ι V)), ψ ∈ holeSector ι V false a →
      (inner ℂ ψ (Matrix.toEuclideanLin (holeT ι V) ψ)).re ≤ (a : ℝ) * ‖ψ‖ ^ 2

/-- **`ContentBound`** (plan name): the content bound for every `a`. -/
def ContentBound : Prop := ∀ a : ℕ, ContentBoundAt a

/-- **Two-sided content bound at `(a, a')`.** On the one-hole vectors whose remaining sites have
first row at most `a` and first column at most `a'`, `‖T ψ‖ ≤ max(a, a') ‖ψ‖` (the contents of the
addable boxes of `α` lie in `[−ℓ(α), α₁] ⊆ [−a', a]`). -/
def ContentBoundTwoSidedAt (a a' : ℕ) : Prop :=
  ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    (ψ : EuclideanSpace ℂ (HoleIdx ι V)), ψ ∈ holeSector ι V false a →
      ψ ∈ holeSector ι V true a' →
        ‖Matrix.toEuclideanLin (holeT ι V) ψ‖ ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖

/-- The two-sided content bound for all `a, a'`. -/
def ContentBoundTwoSided : Prop := ∀ a a' : ℕ, ContentBoundTwoSidedAt a a'

/-! ### The port bounds `eq:portbound` -/

/-- **`eq:portbound`, first inequality, at `a`** (`[L6]`, X1). For every list of sites `ι`,
letters `V` (`h = |V|`) and spectator `E`, the insertion is bounded on the one-hole sector of
first row at most `a`: `‖V ψ‖² ≤ (1 + a/h) ‖ψ‖²`. -/
def PortBoundAt (a : ℕ) : Prop :=
  ∀ (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)),
    ψ ∈ holeSectorE ι V E false a →
      ‖Matrix.toEuclideanLin (insertVE ι V E) ψ‖ ^ 2 ≤
        (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2

/-- **`PortBound`** (plan name; master plan Part 3.5): the first inequality of `eq:portbound` for
every `a`. -/
def PortBound : Prop := ∀ a : ℕ, PortBoundAt a

/-- **`eq:portbound`, second inequality, at `(a, a')`** (`[L6]`, X2). On the one-hole vectors
whose remaining sites have first row at most `a` and first column at most `a'`:
`‖(V†V − I) ψ‖ ≤ (max(a, a')/h) ‖ψ‖`. -/
def PortBoundTwoSidedAt (a a' : ℕ) : Prop :=
  ∀ (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)),
    ψ ∈ holeSectorE ι V E false a → ψ ∈ holeSectorE ι V E true a' →
      ‖Matrix.toEuclideanLin ((insertVE ι V E)ᴴ * insertVE ι V E - 1) ψ‖ ≤
        ((max a a' : ℕ) : ℝ) / Fintype.card V * ‖ψ‖

/-- **`PortBoundTwoSided`** (plan name; needed by the fixed-error track, R20): the second
inequality of `eq:portbound` for all `a, a'`. -/
def PortBoundTwoSided : Prop := ∀ a a' : ℕ, PortBoundTwoSidedAt a a'

/-! ### Reductions and bridges -/

section BridgeHelpers

private theorem holeIdx_ext {ι V : Type*} {i₁ i₂ : ι} (h : i₁ = i₂)
    {f : {j // j ≠ i₁} → V} {g : {j // j ≠ i₂} → V}
    (hfg : ∀ l (h1 : l ≠ i₁) (h2 : l ≠ i₂), f ⟨l, h1⟩ = g ⟨l, h2⟩) :
    (⟨i₁, f⟩ : HoleIdx ι V) = ⟨i₂, g⟩ := by
  subst h
  congr 1
  funext ⟨l, hl⟩
  exact hfg l hl hl

private def holeEquiv {ι κ V : Type*} (e : ι ≃ κ) : HoleIdx ι V ≃ HoleIdx κ V where
  toFun c := ⟨e c.1, fun j => c.2 ⟨e.symm j.1, fun h => j.2 (by
    have := congrArg e h; simpa using this)⟩⟩
  invFun d := ⟨e.symm d.1, fun j => d.2 ⟨e j.1, fun h => j.2 (by
    have := congrArg e.symm h; simpa using this)⟩⟩
  left_inv c := by
    cases c with
    | mk i y =>
      refine holeIdx_ext (e.symm_apply_apply i) fun l h1 h2 => ?_
      dsimp only
      congr 1
      exact Subtype.ext (e.symm_apply_apply l)
  right_inv d := by
    cases d with
    | mk i y =>
      refine holeIdx_ext (e.apply_symm_apply i) fun l h1 h2 => ?_
      dsimp only
      congr 1
      exact Subtype.ext (e.apply_symm_apply l)

private theorem isFieldMap_holeEquiv {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) :
    (holeSites ι V).IsFieldMap ((holeSites κ V).comap e.toEmbedding) id (holeEquiv e) where
  get_map j c := by
    cases c with
    | mk i y =>
      simp only [SiteFamily.comap_lens, holeSites_lens, holeLens_get, Equiv.toEmbedding_apply,
        holeEquiv, Equiv.coe_fn_mk, Option.map_id_apply]
      by_cases h : j = i
      · subst h; simp
      · have he : e j ≠ e i := e.injective.ne h
        simp only [h, he, dite_false, Option.some.injEq]
        congr 1
        exact Subtype.ext (e.symm_apply_apply j)
  set_map j c v := by
    cases c with
    | mk i y =>
      simp only [SiteFamily.comap_lens, holeSites_lens, holeLens_set, Equiv.toEmbedding_apply,
        holeEquiv, Equiv.coe_fn_mk]
      by_cases h : j = i
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
      · have he : e j ≠ e i := e.injective.ne h
        rw [dif_neg he, dif_neg h]
        refine holeIdx_ext rfl fun l h1 h2 => ?_
        by_cases hlj : l = e j
        · subst hlj
          dsimp only
          rw [Function.update_apply, if_pos rfl, Function.update_apply,
            if_pos (Subtype.ext (e.symm_apply_apply j))]
          rfl
        · have hsub1 : (⟨l, h1⟩ : {x // x ≠ e i}) ≠ ⟨e j, he⟩ := fun hh =>
            hlj (congrArg Subtype.val hh)
          have hsub2 : (⟨e.symm l, fun hx => h1 (by have := congrArg e hx; simpa using this)⟩ :
              {x // x ≠ i}) ≠ ⟨j, h⟩ := fun hh =>
            hlj (by have := congrArg e (congrArg Subtype.val hh); simpa using this)
          dsimp only
          rw [Function.update_of_ne hsub1, Function.update_of_ne hsub2]

private theorem holeT_holeEquiv {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq V] (e : ι ≃ κ) (c d : HoleIdx ι V) :
    holeT κ V (holeEquiv e c) (holeEquiv e d) = holeT ι V c d := by
  rw [holeT_apply, holeT_apply]
  dsimp only [holeEquiv, Equiv.coe_fn_mk]
  by_cases h : c.1 = d.1
  · rw [dif_pos (congrArg e h), dif_pos h]
  · have he : e c.1 ≠ e d.1 := e.injective.ne h
    rw [dif_neg he, dif_neg h]
    have hd_ne : e.symm (e d.1) ≠ c.1 := by simpa using Ne.symm h
    have hc_ne : e.symm (e c.1) ≠ d.1 := by simpa using h
    have hiff : (c.2 ⟨e.symm (e d.1), hd_ne⟩ = d.2 ⟨e.symm (e c.1), hc_ne⟩ ∧
        ∀ (l : κ) (hc : l ≠ e c.1) (hd : l ≠ e d.1),
          c.2 ⟨e.symm l, fun hx => hc (by have := congrArg e hx; simpa using this)⟩ =
          d.2 ⟨e.symm l, fun hx => hd (by have := congrArg e hx; simpa using this)⟩) ↔
      (c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩) := by
      have h1 : (⟨e.symm (e d.1), hd_ne⟩ : {x // x ≠ c.1}) = ⟨d.1, Ne.symm h⟩ :=
        Subtype.ext (e.symm_apply_apply d.1)
      have h2 : (⟨e.symm (e c.1), hc_ne⟩ : {x // x ≠ d.1}) = ⟨c.1, h⟩ :=
        Subtype.ext (e.symm_apply_apply c.1)
      rw [h1, h2]
      refine and_congr_right fun _ => ⟨fun hall l hc hd => ?_, fun hall l hc hd => ?_⟩
      · have := hall (e l) (e.injective.ne hc) (e.injective.ne hd)
        have ha : (⟨e.symm (e l), fun hx => e.injective.ne hc (by have := congrArg e hx; simpa using this)⟩ :
            {x // x ≠ c.1}) = ⟨l, hc⟩ :=
          Subtype.ext (e.symm_apply_apply l)
        have hb : (⟨e.symm (e l), fun hx => e.injective.ne hd (by have := congrArg e hx; simpa using this)⟩ :
            {x // x ≠ d.1}) = ⟨l, hd⟩ :=
          Subtype.ext (e.symm_apply_apply l)
        rwa [ha, hb] at this
      · exact hall (e.symm l)
          (fun hx => hc (by have := congrArg e hx; simpa using this))
          (fun hx => hd (by have := congrArg e hx; simpa using this))
    by_cases hc : c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]

private theorem reindex_apply {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ψ : EuclideanSpace ℂ α) (b : β) :
    Matrix.toEuclideanLin ((1 : Matrix β β ℂ).submatrix id e) ψ b = ψ (e.symm b) := by
  change (((1 : Matrix β β ℂ).submatrix id e) *ᵥ WithLp.ofLp ψ) b = ψ (e.symm b)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e.symm b)]
  · simp [Matrix.submatrix_apply, Matrix.one_apply]
  · intro a _ ha
    have hne : b ≠ e a := fun heq => ha (by rw [heq, e.symm_apply_apply])
    simp [Matrix.submatrix_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem reindex_norm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (ψ : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin ((1 : Matrix β β ℂ).submatrix id e) ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanLin ((1 : Matrix β β ℂ).submatrix id e) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, reindex_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  nlinarith [norm_nonneg (Matrix.toEuclideanLin ((1 : Matrix β β ℂ).submatrix id e) ψ), norm_nonneg ψ]

private theorem reindex_holeT_mulVec {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ (HoleIdx ι V)) :
    Matrix.toEuclideanLin (holeT κ V)
        (Matrix.toEuclideanLin ((1 : Matrix (HoleIdx κ V) (HoleIdx κ V) ℂ).submatrix id (holeEquiv e)) ψ) =
      Matrix.toEuclideanLin ((1 : Matrix (HoleIdx κ V) (HoleIdx κ V) ℂ).submatrix id (holeEquiv e))
        (Matrix.toEuclideanLin (holeT ι V) ψ) := by
  ext d
  change (holeT κ V *ᵥ WithLp.ofLp (Matrix.toEuclideanLin
    ((1 : Matrix (HoleIdx κ V) (HoleIdx κ V) ℂ).submatrix id (holeEquiv e)) ψ)) d = _
  rw [reindex_apply]
  change _ = (holeT ι V *ᵥ WithLp.ofLp ψ) ((holeEquiv e).symm d)
  simp only [Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv (holeEquiv e).symm _ _ fun d' => ?_)
  rw [reindex_apply]
  have heq : holeT κ V d d' = holeT ι V ((holeEquiv e).symm d) ((holeEquiv e).symm d') := by
    have := holeT_holeEquiv e ((holeEquiv e).symm d) ((holeEquiv e).symm d')
    simpa only [(holeEquiv e).apply_symm_apply] using this
  rw [heq]

private theorem reindex_mem_holeSector {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V] (e : ι ≃ κ)
    (t : Bool) (a : ℕ) {ψ : EuclideanSpace ℂ (HoleIdx ι V)} (hψ : ψ ∈ holeSector ι V t a) :
    Matrix.toEuclideanLin ((1 : Matrix (HoleIdx κ V) (HoleIdx κ V) ℂ).submatrix id (holeEquiv e)) ψ ∈
      holeSector κ V t a := by
  have hm := (isFieldMap_holeEquiv (V := V) e).mapsTo_sector Function.injective_id
    (holeEquiv e).injective t a Finset.univ hψ
  rwa [SiteFamily.comap_sector, Finset.map_univ_equiv] at hm

private theorem norm_sq_toEuclideanLin {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β α ℂ) (ψ : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin M ψ‖ ^ 2 =
      (inner ℂ ψ (Matrix.toEuclideanLin (Mᴴ * M) ψ)).re := by
  have h1 : (‖Matrix.toEuclideanLin M ψ‖ ^ 2 : ℝ) =
      (inner ℂ (Matrix.toEuclideanLin M ψ) (Matrix.toEuclideanLin M ψ)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change (M *ᵥ WithLp.ofLp ψ) ⬝ᵥ star (M *ᵥ WithLp.ofLp ψ) =
    ((Mᴴ * M) *ᵥ WithLp.ofLp ψ) ⬝ᵥ star (WithLp.ofLp ψ)
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, dotProduct_comm]

private theorem norm_toEuclideanLin_hermProj_le {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hH : P.IsHermitian) (hI : P * P = P) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin P v‖ ≤ ‖v‖ := by
  let ψ := Matrix.toEuclideanLin P v
  have hself : inner ℂ ψ (v - ψ) = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ψ, WithLp.ofLp_sub]
    change (WithLp.ofLp v - P *ᵥ WithLp.ofLp v) ⬝ᵥ star (P *ᵥ WithLp.ofLp v) = 0
    rw [Matrix.star_mulVec, hH.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, hI, sub_self, dotProduct_zero]
  have hpyth : ‖v‖ ^ 2 = ‖ψ‖ ^ 2 + ‖v - ψ‖ ^ 2 := by
    have hv : v = ψ + (v - ψ) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ) ψ (v - ψ), hself, map_zero, mul_zero, add_zero]
  have hsq : ‖ψ‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v - ψ‖]
  nlinarith [norm_nonneg ψ, norm_nonneg v]

end BridgeHelpers

/-- It suffices to prove the content bound on the sites `Fin k` (relabel `ι ≃ Fin |ι|`). -/
theorem contentBoundAt_of_fin {a : ℕ}
    (h : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (ψ : EuclideanSpace ℂ (HoleIdx (Fin k) V)), ψ ∈ holeSector (Fin k) V false a →
        (inner ℂ ψ (Matrix.toEuclideanLin (holeT (Fin k) V) ψ)).re ≤ (a : ℝ) * ‖ψ‖ ^ 2) :
    ContentBoundAt a := by
  intro ι V _ _ _ _ _ ψ hψ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let R := (1 : Matrix (HoleIdx (Fin (Fintype.card ι)) V) (HoleIdx (Fin (Fintype.card ι)) V) ℂ).submatrix
    id (holeEquiv e)
  let ψ' := Matrix.toEuclideanLin R ψ
  have hbound := h (Fintype.card ι) V ψ' (reindex_mem_holeSector e false a hψ)
  have hnorm : ‖ψ'‖ = ‖ψ‖ := reindex_norm (holeEquiv e) ψ
  have hinner : inner ℂ ψ' (Matrix.toEuclideanLin (holeT (Fin (Fintype.card ι)) V) ψ') =
      inner ℂ ψ (Matrix.toEuclideanLin (holeT ι V) ψ) := by
    rw [reindex_holeT_mulVec e ψ]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ψ', R,
      reindex_apply]
    exact Fintype.sum_equiv (holeEquiv e).symm _ _ fun _ => rfl
  rwa [hinner, hnorm] at hbound

/-- It suffices to prove the two-sided content bound on the sites `Fin k`. -/
theorem contentBoundTwoSidedAt_of_fin {a a' : ℕ}
    (h : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (ψ : EuclideanSpace ℂ (HoleIdx (Fin k) V)), ψ ∈ holeSector (Fin k) V false a →
        ψ ∈ holeSector (Fin k) V true a' →
          ‖Matrix.toEuclideanLin (holeT (Fin k) V) ψ‖ ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖) :
    ContentBoundTwoSidedAt a a' := by
  intro ι V _ _ _ _ _ ψ hψ1 hψ2
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let R := (1 : Matrix (HoleIdx (Fin (Fintype.card ι)) V) (HoleIdx (Fin (Fintype.card ι)) V) ℂ).submatrix
    id (holeEquiv e)
  let ψ' := Matrix.toEuclideanLin R ψ
  have hbound := h (Fintype.card ι) V ψ'
    (reindex_mem_holeSector e false a hψ1) (reindex_mem_holeSector e true a' hψ2)
  have hnorm : ‖ψ'‖ = ‖ψ‖ := reindex_norm (holeEquiv e) ψ
  have hTnorm : ‖Matrix.toEuclideanLin (holeT (Fin (Fintype.card ι)) V) ψ'‖ =
      ‖Matrix.toEuclideanLin (holeT ι V) ψ‖ := by
    rw [reindex_holeT_mulVec e ψ, reindex_norm (holeEquiv e)]
  rwa [hTnorm, hnorm] at hbound

/-- The content bound gives the port bound (`insertVE_gram`, slices of the spectator). -/
theorem portBoundAt_of_contentBoundAt {a : ℕ} (h : ContentBoundAt a) : PortBoundAt a := by
  intro ι V E _ _ _ _ _ _ _ ψ hψ
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_sq_toEuclideanLin, insertVE_gram, Matrix.add_kronecker, Matrix.one_kronecker_one,
    Matrix.smul_kronecker, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, Complex.add_re]
  have h1 : (inner ℂ ψ (Matrix.toEuclideanLin (1 : Matrix (HoleIdx ι V × E) _ ℂ) ψ)).re =
      ‖ψ‖ ^ 2 := by
    have hone : Matrix.toEuclideanLin (1 : Matrix (HoleIdx ι V × E) _ ℂ) ψ = ψ := by
      ext p; simp
    rw [hone, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (((Fintype.card V : ℂ)⁻¹) *
      inner ℂ ψ (Matrix.toEuclideanLin (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) ψ)).re =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ e : E, (inner ℂ (WithLp.toLp 2 fun c => ψ (c, e))
          (Matrix.toEuclideanLin (holeT ι V) (WithLp.toLp 2 fun c => ψ (c, e)))).re := by
    have hc : (Fintype.card V : ℂ)⁻¹ = (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Fintype.sum_prod_type, Complex.re_sum, Matrix.toLpLin_apply, kronecker_one_mulVec]
    exact Finset.sum_comm
  rw [h1, h2]
  have hslices := (mem_holeSectorE_iff ι V E false a ψ).mp hψ
  have hsum_le : ∑ e : E, (inner ℂ (WithLp.toLp 2 fun c => ψ (c, e))
        (Matrix.toEuclideanLin (holeT ι V) (WithLp.toLp 2 fun c => ψ (c, e)))).re ≤
      (a : ℝ) * ‖ψ‖ ^ 2 := by
    calc ∑ e : E, (inner ℂ (WithLp.toLp 2 fun c => ψ (c, e))
            (Matrix.toEuclideanLin (holeT ι V) (WithLp.toLp 2 fun c => ψ (c, e)))).re
        ≤ ∑ e : E, (a : ℝ) * ‖(WithLp.toLp 2 fun c => ψ (c, e) : EuclideanSpace ℂ (HoleIdx ι V))‖ ^ 2 :=
          Finset.sum_le_sum fun e _ => h ι V _ (hslices e)
      _ = (a : ℝ) * ∑ e : E, ∑ c : HoleIdx ι V, ‖ψ (c, e)‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
      _ = (a : ℝ) * ‖ψ‖ ^ 2 := by
          rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hV_pos.le)
  have heq : ‖ψ‖ ^ 2 + (Fintype.card V : ℝ)⁻¹ * ((a : ℝ) * ‖ψ‖ ^ 2) =
      (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 := by
    rw [div_eq_mul_inv]; ring
  linarith

/-- **`portBound_of_contentBound`** (plan name). -/
theorem portBound_of_contentBound (h : ContentBound) : PortBound :=
  fun a => portBoundAt_of_contentBoundAt (h a)

/-- The two-sided content bound gives the two-sided port bound. -/
theorem portBoundTwoSidedAt_of_contentBoundTwoSidedAt {a a' : ℕ}
    (h : ContentBoundTwoSidedAt a a') : PortBoundTwoSidedAt a a' := by
  intro ι V E _ _ _ _ _ _ _ ψ hψ1 hψ2
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hgram : (insertVE ι V E)ᴴ * insertVE ι V E - 1 =
      (Fintype.card V : ℂ)⁻¹ • (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) := by
    rw [insertVE_gram, Matrix.add_kronecker, Matrix.one_kronecker_one, Matrix.smul_kronecker,
      add_sub_cancel_left]
  rw [hgram, map_smul, LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hs1 := (mem_holeSectorE_iff ι V E false a ψ).mp hψ1
  have hs2 := (mem_holeSectorE_iff ι V E true a' ψ).mp hψ2
  have hsq : ‖Matrix.toEuclideanLin (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) ψ‖ ^ 2 ≤
      (((max a a' : ℕ) : ℝ) * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ e : E, ∑ c : HoleIdx ι V,
            ‖(Matrix.toEuclideanLin (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) ψ) (c, e)‖ ^ 2
        = ∑ e : E, ‖Matrix.toEuclideanLin (holeT ι V)
            (WithLp.toLp 2 fun c => ψ (c, e))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ => ?_
          change ‖((holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ WithLp.ofLp ψ) (c, e)‖ ^ 2 = _
          rw [kronecker_one_mulVec]
          rfl
      _ ≤ ∑ e : E, (((max a a' : ℕ) : ℝ) *
            ‖(WithLp.toLp 2 fun c => ψ (c, e) : EuclideanSpace ℂ (HoleIdx ι V))‖) ^ 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          have he := h ι V _ (hs1 e) (hs2 e)
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (holeT ι V) (WithLp.toLp 2 fun c => ψ (c, e))),
            norm_nonneg (WithLp.toLp 2 fun c => ψ (c, e) : EuclideanSpace ℂ (HoleIdx ι V))]
      _ = ((max a a' : ℕ) : ℝ) ^ 2 * ∑ e : E, ∑ c : HoleIdx ι V, ‖ψ (c, e)‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      _ = (((max a a' : ℕ) : ℝ) * ‖ψ‖) ^ 2 := by
          rw [Finset.sum_comm, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hT_le : ‖Matrix.toEuclideanLin (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) ψ‖ ≤
      ((max a a' : ℕ) : ℝ) * ‖ψ‖ := by
    have hrhs_nn : 0 ≤ ((max a a' : ℕ) : ℝ) * ‖ψ‖ := by positivity
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (holeT ι V ⊗ₖ (1 : Matrix E E ℂ)) ψ)]
  have := mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hV_pos.le)
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this

theorem portBoundTwoSided_of_contentBoundTwoSided (h : ContentBoundTwoSided) :
    PortBoundTwoSided :=
  fun a a' => portBoundTwoSidedAt_of_contentBoundTwoSidedAt (h a a')

/-! ### Forms for the consumers -/

section Forms

variable {a a' : ℕ} (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [Nonempty V] [Fintype E] [DecidableEq E]

/-- **`V†` on the full-list sectors** (deletion cannot increase the first row): on the full-list
sector of first row at most `a`, `‖V† ψ‖² ≤ (1 + a/h) ‖ψ‖²`. -/
theorem PortBoundAt.norm_conjTranspose_sq_le (hPB : PortBoundAt a)
    (ψ : EuclideanSpace ℂ (FullIdx ι V × E)) (hψ : ψ ∈ fullSectorE ι V E false a) :
    ‖Matrix.toEuclideanLin (insertVE ι V E)ᴴ ψ‖ ^ 2 ≤
      (1 + (a : ℝ) / Fintype.card V) * ‖ψ‖ ^ 2 := by
  set M := insertVE ι V E
  set φ := Matrix.toEuclideanLin Mᴴ ψ
  set c : ℝ := 1 + (a : ℝ) / Fintype.card V
  have hc : 0 ≤ c := by positivity
  have hφ_mem : φ ∈ holeSectorE ι V E false a :=
    insertVE_conjTranspose_mapsTo ι V E false a hψ
  have hVφ_sq : ‖Matrix.toEuclideanLin M φ‖ ^ 2 ≤ c * ‖φ‖ ^ 2 := hPB ι V E φ hφ_mem
  have hVφ : ‖Matrix.toEuclideanLin M φ‖ ≤ Real.sqrt c * ‖φ‖ := by
    have hrhs_sq : (Real.sqrt c * ‖φ‖) ^ 2 = c * ‖φ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc]
    exact le_of_sq_le_sq (by rw [hrhs_sq]; exact hVφ_sq) (by positivity)
  have hadj : inner ℂ φ φ = inner ℂ (Matrix.toEuclideanLin M φ) ψ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (Mᴴ *ᵥ WithLp.ofLp ψ) ⬝ᵥ star (WithLp.ofLp φ) =
      WithLp.ofLp ψ ⬝ᵥ star (M *ᵥ WithLp.ofLp φ)
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hcs : ‖φ‖ ^ 2 ≤ Real.sqrt c * ‖φ‖ * ‖ψ‖ := by
    calc ‖φ‖ ^ 2 = (inner ℂ φ φ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = (inner ℂ (Matrix.toEuclideanLin M φ) ψ).re := by rw [hadj]
      _ ≤ ‖inner ℂ (Matrix.toEuclideanLin M φ) ψ‖ := Complex.re_le_norm _
      _ ≤ ‖Matrix.toEuclideanLin M φ‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt c * ‖φ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_right hVφ (norm_nonneg ψ)
  by_cases h0 : ‖φ‖ = 0
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm h0)
    have hφ_le : ‖φ‖ ≤ Real.sqrt c * ‖ψ‖ := by nlinarith
    calc ‖φ‖ ^ 2 ≤ (Real.sqrt c * ‖ψ‖) ^ 2 := by
          nlinarith [norm_nonneg φ, Real.sqrt_nonneg c, norm_nonneg ψ]
      _ = c * ‖ψ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]

/-- Compressed Loewner form of the port bound: `P_a V†V P_a ⪯ (1 + a/h) P_a`, with `P_a` the
projection onto the one-hole sector of first row at most `a`. -/
theorem PortBoundAt.sectorProj_mul_gram_mul_sectorProj_le (hPB : PortBoundAt a) :
    (holeSitesE ι V E).sectorProj false a Finset.univ *
        ((insertVE ι V E)ᴴ * insertVE ι V E) *
        (holeSitesE ι V E).sectorProj false a Finset.univ ≤
      ((1 + (a : ℝ) / Fintype.card V : ℝ) : ℂ) •
        (holeSitesE ι V E).sectorProj false a Finset.univ := by
  set P := (holeSitesE ι V E).sectorProj false a Finset.univ
  set M := insertVE ι V E
  set c : ℝ := 1 + (a : ℝ) / Fintype.card V
  have hP_herm : P.IsHermitian := (holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ
  have hP_idem : P * P = P := (holeSitesE ι V E).sectorProj_mul_self false a Finset.univ
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · show ((c : ℂ) • P - P * (Mᴴ * M) * P)ᴴ = (c : ℂ) • P - P * (Mᴴ * M) * P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hP_herm.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hP_herm.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  · let ψ : EuclideanSpace ℂ (HoleIdx ι V × E) := Matrix.toEuclideanLin P (WithLp.toLp 2 v)
    have hψ_mem : ψ ∈ holeSectorE ι V E false a := by
      rw [holeSectorE, ← (holeSitesE ι V E).range_sectorProj]
      exact ⟨WithLp.toLp 2 v, rfl⟩
    have h1 : star v ⬝ᵥ (((c : ℂ) • P) *ᵥ v) = ((c * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hp : star v ⬝ᵥ (P *ᵥ v) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        calc star v ⬝ᵥ (P *ᵥ v)
            = star v ⬝ᵥ ((Pᴴ * P) *ᵥ v) := by rw [hP_herm.eq, hP_idem]
          _ = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = inner ℂ ψ ψ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
              rfl
          _ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hp, Complex.ofReal_mul]
    have h2 : star v ⬝ᵥ ((P * (Mᴴ * M) * P) *ᵥ v) = ((‖Matrix.toEuclideanLin M ψ‖ ^ 2 : ℝ) : ℂ) := by
      calc star v ⬝ᵥ ((P * (Mᴴ * M) * P) *ᵥ v)
          = star (P *ᵥ v) ⬝ᵥ ((Mᴴ * M) *ᵥ (P *ᵥ v)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              ← hP_herm.eq, ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, hP_herm.eq]
        _ = star (M *ᵥ (P *ᵥ v)) ⬝ᵥ (M *ᵥ (P *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        _ = inner ℂ (Matrix.toEuclideanLin M ψ) (Matrix.toEuclideanLin M ψ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            rfl
        _ = ((‖Matrix.toEuclideanLin M ψ‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub, Complex.zero_le_real]
    linarith [hPB ι V E ψ hψ_mem]

open scoped Matrix.Norms.L2Operator

/-- Operator form of the port bound: `‖V P_a‖ ≤ √(1 + a/h)`. -/
theorem PortBoundAt.norm_mul_sectorProj_le (hPB : PortBoundAt a) :
    ‖insertVE ι V E * (holeSitesE ι V E).sectorProj false a Finset.univ‖ ≤
      Real.sqrt (1 + (a : ℝ) / Fintype.card V) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set P := (holeSitesE ι V E).sectorProj false a Finset.univ
  set M := insertVE ι V E
  set c : ℝ := 1 + (a : ℝ) / Fintype.card V
  have hc : 0 ≤ c := by positivity
  let ψ := Matrix.toEuclideanLin P v
  have hψ_mem : ψ ∈ holeSectorE ι V E false a := by
    rw [holeSectorE, ← (holeSitesE ι V E).range_sectorProj]
    exact ⟨v, rfl⟩
  have hψ_le : ‖ψ‖ ≤ ‖v‖ := norm_toEuclideanLin_hermProj_le
    ((holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ)
    ((holeSitesE ι V E).sectorProj_mul_self false a Finset.univ) v
  have hsq : ‖Matrix.toEuclideanLin (M * P) v‖ ^ 2 ≤ (Real.sqrt c * ‖v‖) ^ 2 := by
    have hcomp : Matrix.toEuclideanLin (M * P) v = Matrix.toEuclideanLin M ψ := by
      simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp, mul_pow, Real.sq_sqrt hc]
    calc ‖Matrix.toEuclideanLin M ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := hPB ι V E ψ hψ_mem
      _ ≤ c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ψ, norm_nonneg v]) hc
  change ‖Matrix.toEuclideanLin (M * P) v‖ ≤ Real.sqrt c * ‖v‖
  exact le_of_sq_le_sq hsq (by positivity)

/-- Operator form on the full-list sectors: `‖V† Q_a‖ ≤ √(1 + a/h)`, with `Q_a` the projection
onto the full-list sector of first row at most `a`. -/
theorem PortBoundAt.norm_conjTranspose_mul_sectorProj_le (hPB : PortBoundAt a) :
    ‖(insertVE ι V E)ᴴ * (fullSitesE ι V E).sectorProj false a Finset.univ‖ ≤
      Real.sqrt (1 + (a : ℝ) / Fintype.card V) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set Q := (fullSitesE ι V E).sectorProj false a Finset.univ
  set M := insertVE ι V E
  set c : ℝ := 1 + (a : ℝ) / Fintype.card V
  have hc : 0 ≤ c := by positivity
  let ψ := Matrix.toEuclideanLin Q v
  have hψ_mem : ψ ∈ fullSectorE ι V E false a := by
    rw [fullSectorE, ← (fullSitesE ι V E).range_sectorProj]
    exact ⟨v, rfl⟩
  have hψ_le : ‖ψ‖ ≤ ‖v‖ := norm_toEuclideanLin_hermProj_le
    ((fullSitesE ι V E).sectorProj_isHermitian false a Finset.univ)
    ((fullSitesE ι V E).sectorProj_mul_self false a Finset.univ) v
  have hsq : ‖Matrix.toEuclideanLin (Mᴴ * Q) v‖ ^ 2 ≤ (Real.sqrt c * ‖v‖) ^ 2 := by
    have hcomp : Matrix.toEuclideanLin (Mᴴ * Q) v = Matrix.toEuclideanLin Mᴴ ψ := by
      simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp, mul_pow, Real.sq_sqrt hc]
    calc ‖Matrix.toEuclideanLin Mᴴ ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 :=
          hPB.norm_conjTranspose_sq_le ι V E ψ hψ_mem
      _ ≤ c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ψ, norm_nonneg v]) hc
  change ‖Matrix.toEuclideanLin (Mᴴ * Q) v‖ ≤ Real.sqrt c * ‖v‖
  exact le_of_sq_le_sq hsq (by positivity)

/-- Operator form of the two-sided port bound: `‖(V†V − I) P_a P'_{a'}‖ ≤ max(a, a')/h`, with
`P_a` (rows) and `P'_{a'}` (columns) the commuting sector projections of the one-hole space. -/
theorem PortBoundTwoSidedAt.norm_gram_sub_one_mul_le (hPB : PortBoundTwoSidedAt a a') :
    ‖((insertVE ι V E)ᴴ * insertVE ι V E - 1) *
        ((holeSitesE ι V E).sectorProj false a Finset.univ *
          (holeSitesE ι V E).sectorProj true a' Finset.univ)‖ ≤
      ((max a a' : ℕ) : ℝ) / Fintype.card V := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set P₁ := (holeSitesE ι V E).sectorProj false a Finset.univ
  set P₂ := (holeSitesE ι V E).sectorProj true a' Finset.univ
  set D := (insertVE ι V E)ᴴ * insertVE ι V E - 1
  have hcomm : P₁ * P₂ = P₂ * P₁ :=
    ((holeSitesE ι V E).sectorProj_commute_nested false true a a' (Or.inl Finset.Subset.rfl)).eq
  let ψ := Matrix.toEuclideanLin (P₁ * P₂) v
  have hψ1 : ψ ∈ holeSectorE ι V E false a := by
    rw [holeSectorE, ← (holeSitesE ι V E).range_sectorProj]
    exact ⟨Matrix.toEuclideanLin P₂ v, by simp [P₁, ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  have hψ2 : ψ ∈ holeSectorE ι V E true a' := by
    rw [holeSectorE, ← (holeSitesE ι V E).range_sectorProj]
    exact ⟨Matrix.toEuclideanLin P₁ v, by
      simp [P₂, ψ, hcomm, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  have hψ_le : ‖ψ‖ ≤ ‖v‖ := by
    have hcomp : ψ = Matrix.toEuclideanLin P₁ (Matrix.toEuclideanLin P₂ v) := by
      simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp]
    exact (norm_toEuclideanLin_hermProj_le
      ((holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ)
      ((holeSitesE ι V E).sectorProj_mul_self false a Finset.univ) _).trans
      (norm_toEuclideanLin_hermProj_le
        ((holeSitesE ι V E).sectorProj_isHermitian true a' Finset.univ)
        ((holeSitesE ι V E).sectorProj_mul_self true a' Finset.univ) v)
  have hcomp : Matrix.toEuclideanLin (D * (P₁ * P₂)) v = Matrix.toEuclideanLin D ψ := by
    simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change ‖Matrix.toEuclideanLin (D * (P₁ * P₂)) v‖ ≤ ((max a a' : ℕ) : ℝ) / Fintype.card V * ‖v‖
  rw [hcomp]
  exact (hPB ι V E ψ hψ1 hψ2).trans (mul_le_mul_of_nonneg_left hψ_le (by positivity))

end Forms

end

end Indefinite.LApp
