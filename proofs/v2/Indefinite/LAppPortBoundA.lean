import Indefinite.LAppSymSectors

/-!
# The one-hole space of port-based teleportation, part A (`LAppPortBoundA`)

First part of the Tier C module `LAppPortBound` (row `LAppPortBound` of Tier C outline,
Part 5.6). Consumers import `Indefinite.LAppPortBound`, which imports this file and states the
port bounds `PortBound`, `PortBoundTwoSided` and `ContentBound` (master plan Part 3.5).

**Paper.** Appendix C (`locations.tex`), subsection `app:port`: a center of dimension `h` and a
list of partners; `V_i` inserts a normalized Bell pair on the center and the missing partner `i`,
and `V = (V_i)_i` acts on the direct sum over the missing partner. The sectors of `eq:portbound`
are those "where the remaining sites have Young diagrams of first row at most `a`" (and first
column at most `a'`). An off-diagonal block of `V†V` relabels the hole with factor `1/h`, so
`h(V†V − I)` is the sum of the transpositions that move the missing position (`holeT`).

**Plan.** lower-bound appendix outline: Def B.5 (`𝒢_a = ker N_{a+1}`), `[L6]` (the one-hole space
`⊕_i (ℂ^h)^{⊗([k]∖{i})}` and the companions (a)–(c)), `[L15]` (step (5): the bound for a subspace of
each site), E1 (Part 3), §5.1 entry `LAppPortBound`. Tier C outline: Part 3.5 (row
`PortBound`, `PortBoundTwoSided`), Part 5.6 (row `LAppPortBound`), Part 5.11 (`PBTOneHole`).

## Content of this part

* Configurations: `HoleIdx ι V = Σ i, ({j // j ≠ i} → V)` (the hole `i` and the letters of the
  remaining sites: the basis of the one-hole space `⊕_i V^{ι ∖ {i}}`) and
  `FullIdx ι V = V × (ι → V)` (the center letter and the letters of all sites).
* Sites: `holeLens ι V j` (site `j` of the one-hole space, absent at the hole; `holeLens_lawful`,
  `holeLens_indep`) and the site families `holeSites ι V`, `holeSitesE ι V E` (with a spectator
  `E`, for example other registers) and `fullSitesE ι V E` (the partners of the full list; the
  center and the spectator are not sites).
* Sectors (Def B.5 on all sites; `t = false` rows, `t = true` columns): `holeSector ι V t a`,
  `holeSectorE ι V E t a`, `fullSectorE ι V E t a`. By the zero convention the summand with hole
  `i` only sees the (anti)symmetrizers of sets of remaining sites, so `holeSector ι V false a` is
  `⊕_i 𝒢_a(ι ∖ {i})`, the space of `eq:portbound`.
* Transport of sectors along maps of configurations: `SiteFamily.IsFieldMap F F' w φ` (`φ`
  carries the site fields of `F` to those of `F'`, letters mapped by an injective `w`, for example
  the inclusion of a subspace `W ⊆ D` of each site as in `[L15]`); its matrix
  `(1 : Matrix Ω' Ω' ℂ).submatrix id φ` intertwines the (anti)symmetrizers
  (`IsFieldMap.symProjAt_mul`), maps sectors to sectors (`IsFieldMap.mapsTo_sector`) and back
  (`IsFieldMap.conjTranspose_mapsTo_sector`). Sites are relabelled with `SiteFamily.comap`.
* The spectator is inert: `holeSitesE_symProjAt` (`Π_T ⊗ I`), `isFieldMap_holeSitesE_mk` (the
  slice embeddings `c ↦ (c, e)`), `mem_holeSectorE_iff` (a vector is in the sector iff all its
  slices are).
* The transposition sum `holeT ι V`, which is `h(V†V − I)` (`insertV_gram` in `LAppPortBound`), and
  `holeT_isHermitian`.

## Conventions

* `h = Fintype.card V`; the sites are all of `ι` (`Finset.univ`), the hole being absent.
* Matrices act on `EuclideanSpace ℂ _` by `Matrix.toEuclideanLin`, as in `LAppSymSectors`.

## Proof routes

* `holeLens_lawful`, `holeLens_indep`: case on whether the site is the hole (`c.1`); then
  `Function.update_self`, `Function.update_idem`, `Function.update_eq_self`,
  `Function.update_of_ne` and `Function.update_comm` (distinct sites `j ≠ j'` give distinct
  elements of `{l // l ≠ i}`).
* `holeSitesE_symProjAt`: the joint field `(holeSitesE ι V E).lensOn T` is
  `((holeSites ι V).lensOn T).fst` (the `get`s agree definitionally; `writeOn` by induction on the
  list `T.attach.toList`, every write acting on the first factor), then `TC.Lens.op_fst`.
* `IsFieldMap.symProjAt_mul`: put `R = (1 : Matrix Ω' Ω' ℂ).submatrix id φ`, so
  `(X * R) ω' ω = X ω' (φ ω)`, and, `φ` being injective, `(R * Y) (φ ω₀) ω = Y ω₀ ω` and
  `(R * Y) ω' ω = 0` off the range of `φ`. The joint fields satisfy
  `(F'.lensOn T).get (φ ω) = ((F.lensOn T).get ω).map (w ∘ ·)` and
  `(F'.lensOn T).set (φ ω) (w ∘ g) = φ ((F.lensOn T).set ω g)` (`writeOn` by induction on the
  list, `set_map`). On the range both entries are `symMat t (w ∘ g₀) (w ∘ g) = symMat t g₀ g`
  (entries of `wordMat σ` are `[x ∘ σ = y]`, `w` injective) or both vanish
  (`TC.Lens.link_eq_some_iff`). Off the range the left entry vanishes: if
  `(F'.lensOn T).link ω' (φ ω) = some (g', w ∘ g)` then `ω' = (F'.lensOn T).set (φ ω) g'`
  (`set_set`, `set_get` of `lensOn_lawful`); if `g'` takes values in the range of `w` this lies in
  the range of `φ`, otherwise every `wordMat σ g' (w ∘ g)` vanishes.
* `mem_holeSectorE_iff`: (→) the slice is `R_eᴴ ψ` for the slice embedding `R_e`
  (`isFieldMap_holeSitesE_mk`, `IsFieldMap.conjTranspose_mapsTo_sector`); (←)
  `ψ = ∑_e R_e (slice e)` and `IsFieldMap.mapsTo_sector` (a submodule is closed under sums).
* `holeT_isHermitian`: entrywise; the defining condition is symmetric under exchanging the two
  configurations and the entries are real.
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

/-! ### Transport of site fields along maps of configurations -/

namespace SiteFamily

/-- `φ : Ω → Ω'` carries the site fields of `F` (letters `W`) to those of `F'` (letters `D`, a
letter `v` being read as `w v`): reading a site of `φ ω` reads the same site of `ω` (present iff
present), and writing a letter `w v` into a site of `φ ω` is writing `v` into `ω` first. Typical
cases: a relabelling of configurations (`w = id`), the slices of a spectator
(`isFieldMap_holeSitesE_mk`), and the configurations whose letters lie in a subspace `W ⊆ D` of
each site (`w` the inclusion, `[L15]`). Sites are relabelled beforehand with `SiteFamily.comap`. -/
structure IsFieldMap {Ω Ω' ι W D : Type*} (F : SiteFamily Ω ι W) (F' : SiteFamily Ω' ι D)
    (w : W → D) (φ : Ω → Ω') : Prop where
  /-- Reading a site of `φ ω` reads the site of `ω`, letters mapped by `w`. -/
  get_map : ∀ j ω, (F'.lens j).get (φ ω) = ((F.lens j).get ω).map w
  /-- Writing `w v` into a site of `φ ω` is writing `v` into the site of `ω`. -/
  set_map : ∀ j ω v, (F'.lens j).set (φ ω) (w v) = φ ((F.lens j).set ω v)

section FieldMap

variable {Ω Ω' ι W D : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']
  [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  {F : SiteFamily Ω ι W} {F' : SiteFamily Ω' ι D} {w : W → D} {φ : Ω → Ω'}

private theorem writeOn_map {Ω Ω' ι W D : Type*} {F : SiteFamily Ω ι W}
    {F' : SiteFamily Ω' ι D} {w : W → D} {φ : Ω → Ω'} (h : F.IsFieldMap F' w φ)
    (T : Finset ι) (g : T → W) (ω : Ω) :
    F'.writeOn T (w ∘ g) (φ ω) = φ (F.writeOn T g ω) := by
  unfold SiteFamily.writeOn
  induction T.attach.toList generalizing ω with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldr_cons, Function.comp_apply]
    exact (congrArg (fun ω' => (F'.lens i.1).set ω' (w (g i))) (ih ω)).trans (h.set_map i.1 _ (g i))

private theorem lensOn_get_map {Ω Ω' ι W D : Type*} {F : SiteFamily Ω ι W}
    {F' : SiteFamily Ω' ι D} {w : W → D} {φ : Ω → Ω'} (h : F.IsFieldMap F' w φ)
    (T : Finset ι) (ω : Ω) :
    (F'.lensOn T).get (φ ω) = ((F.lensOn T).get ω).map (fun g => w ∘ g) := by
  have hpres : (∀ i : T, ((F'.lens i.1).get (φ ω)).isSome) ↔
      (∀ i : T, ((F.lens i.1).get ω).isSome) := by
    simp only [h.get_map, Option.isSome_map]
  simp only [SiteFamily.lensOn]
  by_cases hp : ∀ i : T, ((F.lens i.1).get ω).isSome
  · rw [dif_pos (hpres.mpr hp), dif_pos hp, Option.map_some]
    congr 1
    funext i
    apply Option.some.inj
    rw [Option.some_get (hpres.mpr hp i), h.get_map, Function.comp_apply,
      ← Option.map_some, Option.some_get (hp i)]
  · rw [dif_neg (mt hpres.mp hp), dif_neg hp, Option.map_none]

private theorem lensOn_set_map {Ω Ω' ι W D : Type*} {F : SiteFamily Ω ι W}
    {F' : SiteFamily Ω' ι D} {w : W → D} {φ : Ω → Ω'} (h : F.IsFieldMap F' w φ)
    (T : Finset ι) (ω : Ω) (g : T → W) :
    (F'.lensOn T).set (φ ω) (w ∘ g) = φ ((F.lensOn T).set ω g) := by
  have hpres : (∀ i : T, ((F'.lens i.1).get (φ ω)).isSome) ↔
      (∀ i : T, ((F.lens i.1).get ω).isSome) := by
    simp only [h.get_map, Option.isSome_map]
  simp only [SiteFamily.lensOn]
  by_cases hp : ∀ i : T, ((F.lens i.1).get ω).isSome
  · rw [if_pos (hpres.mpr hp), if_pos hp, writeOn_map h]
  · rw [if_neg (mt hpres.mp hp), if_neg hp]

private theorem symMat_comp_injective {κ W D : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {w : W → D} (hw : Function.Injective w)
    (t : Bool) (g₁ g₂ : κ → W) :
    symMat (κ := κ) (V := D) t (w ∘ g₁) (w ∘ g₂) = symMat (κ := κ) (V := W) t g₁ g₂ := by
  simp only [symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, SiteFamily.wordMat_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  exact ⟨fun heq => funext fun i => hw (congrFun heq i),
    fun heq => funext fun i => congrArg w (congrFun heq i)⟩

private theorem symMat_eq_zero_of_not_range {κ W D : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype D] [DecidableEq D] (w : W → D) (t : Bool) {g' : κ → D} {g : κ → W}
    (hmiss : ∃ i : κ, ∀ v : W, w v ≠ g' i) :
    symMat (κ := κ) (V := D) t g' (w ∘ g) = 0 := by
  obtain ⟨i, hi⟩ := hmiss
  simp only [symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, SiteFamily.wordMat_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  have hne : g' ∘ σ ≠ w ∘ g := fun heq => hi (g (σ⁻¹ i)) (by
    have := congrFun heq (σ⁻¹ i)
    simpa [Function.comp_apply] using this.symm)
  rw [if_neg hne, mul_zero]

/-- The matrix `[ω' = φ ω]` of a field map intertwines the (anti)symmetrizers of every set of
sites. Both injectivity hypotheses are needed: a non-injective `φ` double counts, and a
non-injective `w` merges letters (the symmetrizer of `D`-words is then not the one of `W`-words). -/
theorem IsFieldMap.symProjAt_mul (h : F.IsFieldMap F' w φ) (hw : Function.Injective w)
    (hφ : Function.Injective φ) (t : Bool) (T : Finset ι) :
    F'.symProjAt t T * (1 : Matrix Ω' Ω' ℂ).submatrix id φ =
      (1 : Matrix Ω' Ω' ℂ).submatrix id φ * F.symProjAt t T := by
  ext ω' ω
  have hlhs : (F'.symProjAt t T * (1 : Matrix Ω' Ω' ℂ).submatrix id φ) ω' ω =
      F'.symProjAt t T ω' (φ ω) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (φ ω)]
    · simp [Matrix.submatrix_apply, Matrix.one_apply]
    · intro x _ hx
      simp [Matrix.submatrix_apply, hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hlhs]
  by_cases hmem : ∃ ω₀ : Ω, ω' = φ ω₀
  · obtain ⟨ω₀, rfl⟩ := hmem
    have hrhs : ((1 : Matrix Ω' Ω' ℂ).submatrix id φ * F.symProjAt t T) (φ ω₀) ω =
        F.symProjAt t T ω₀ ω := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ω₀]
      · simp [Matrix.submatrix_apply, Matrix.one_apply]
      · intro x _ hx
        have hne : φ ω₀ ≠ φ x := fun heq => hx (hφ heq).symm
        simp [Matrix.submatrix_apply, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrhs, SiteFamily.symProjAt, SiteFamily.symProjAt, TC.Lens.op_apply, TC.Lens.op_apply]
    cases h0 : (F.lensOn T).get ω₀ with
    | none =>
      have h0' : (F'.lensOn T).get (φ ω₀) = none := by rw [lensOn_get_map h, h0, Option.map_none]
      rw [TC.Lens.link_of_get_left_eq_none h0', TC.Lens.link_of_get_left_eq_none h0]
      rfl
    | some g₀ =>
      cases h1 : (F.lensOn T).get ω with
      | none =>
        have h1' : (F'.lensOn T).get (φ ω) = none := by rw [lensOn_get_map h, h1, Option.map_none]
        rw [TC.Lens.link_of_get_right_eq_none h1', TC.Lens.link_of_get_right_eq_none h1]
        rfl
      | some g =>
        have h0' : (F'.lensOn T).get (φ ω₀) = some (w ∘ g₀) := by
          rw [lensOn_get_map h, h0, Option.map_some]
        have h1' : (F'.lensOn T).get (φ ω) = some (w ∘ g) := by
          rw [lensOn_get_map h, h1, Option.map_some]
        rw [TC.Lens.link_of_get h0' h1', TC.Lens.link_of_get h0 h1, lensOn_set_map h]
        by_cases hs : (F.lensOn T).set ω₀ g = ω
        · rw [if_pos (congrArg φ hs), if_pos hs, Option.elim_some, Option.elim_some,
            symMat_comp_injective hw]
        · have hs' : φ ((F.lensOn T).set ω₀ g) ≠ φ ω := fun heq => hs (hφ heq)
          rw [if_neg hs', if_neg hs, Option.elim_none, Option.elim_none]
  · have hrhs : ((1 : Matrix Ω' Ω' ℂ).submatrix id φ * F.symProjAt t T) ω' ω = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ω' ≠ φ x := fun heq => hmem ⟨x, heq⟩
      simp [Matrix.submatrix_apply, hne]
    rw [hrhs, SiteFamily.symProjAt, TC.Lens.op_apply]
    cases hl : (F'.lensOn T).link ω' (φ ω) with
    | none => rfl
    | some p =>
      obtain ⟨g', g''⟩ := p
      obtain ⟨hg', hs⟩ := (TC.Lens.link_eq_some_iff (F'.lensOn_lawful T)).mp hl
      have hg'' : (F'.lensOn T).get (φ ω) = some g'' := by
        rw [← hs, (F'.lensOn_lawful T).get_set, hg', Option.map_some]
      rw [lensOn_get_map h] at hg''
      cases hω : (F.lensOn T).get ω with
      | none => rw [hω, Option.map_none] at hg''; cases hg''
      | some g =>
        rw [hω, Option.map_some, Option.some.injEq] at hg''
        subst hg''
        have hmiss : ∃ i : T, ∀ v : W, w v ≠ g' i := by
          by_contra hall
          push Not at hall
          let g₀ : T → W := fun i => Classical.choose (hall i)
          have hwg₀ : w ∘ g₀ = g' := funext fun i => Classical.choose_spec (hall i)
          apply hmem
          refine ⟨(F.lensOn T).set ω g₀, ?_⟩
          calc ω' = (F'.lensOn T).set ω' g' := ((F'.lensOn_lawful T).set_get ω' g' hg').symm
            _ = (F'.lensOn T).set ((F'.lensOn T).set ω' (w ∘ g)) g' :=
                ((F'.lensOn_lawful T).set_set ω' (w ∘ g) g').symm
            _ = (F'.lensOn T).set (φ ω) (w ∘ g₀) := by rw [hs, hwg₀]
            _ = φ ((F.lensOn T).set ω g₀) := lensOn_set_map h T ω g₀
        exact symMat_eq_zero_of_not_range w t hmiss

/-- A field map carries the sectors of `F` into those of `F'` (same sites, bound and twist). -/
theorem IsFieldMap.mapsTo_sector (h : F.IsFieldMap F' w φ) (hw : Function.Injective w)
    (hφ : Function.Injective φ) (t : Bool) (a : ℕ) (sites : Finset ι) :
    Set.MapsTo (Matrix.toEuclideanLin ((1 : Matrix Ω' Ω' ℂ).submatrix id φ))
      (F.sector t a sites) (F'.sector t a sites) := by
  intro ψ hψ
  have hψ' := (F.mem_sector_iff_forall t a sites ψ).1 hψ
  refine (F'.mem_sector_iff_forall t a sites
    (Matrix.toEuclideanLin ((1 : Matrix Ω' Ω' ℂ).submatrix id φ) ψ)).2 fun T hT hTc => ?_
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, h.symProjAt_mul hw hφ,
    ← Matrix.mulVec_mulVec, hψ' T hT hTc, Matrix.mulVec_zero]

/-- The adjoint of a field map (restriction to the image of `φ`) carries the sectors of `F'` back
into those of `F`. -/
theorem IsFieldMap.conjTranspose_mapsTo_sector (h : F.IsFieldMap F' w φ)
    (hw : Function.Injective w) (hφ : Function.Injective φ) (t : Bool) (a : ℕ)
    (sites : Finset ι) :
    Set.MapsTo (Matrix.toEuclideanLin ((1 : Matrix Ω' Ω' ℂ).submatrix id φ)ᴴ)
      (F'.sector t a sites) (F.sector t a sites) := by
  intro ψ hψ
  have hψ' := (F'.mem_sector_iff_forall t a sites ψ).1 hψ
  refine (F.mem_sector_iff_forall t a sites
    (Matrix.toEuclideanLin ((1 : Matrix Ω' Ω' ℂ).submatrix id φ)ᴴ ψ)).2 fun T hT hTc => ?_
  have hc := congrArg Matrix.conjTranspose (h.symProjAt_mul hw hφ t T)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (F'.symProjAt_isHermitian t T).eq,
    (F.symProjAt_isHermitian t T).eq] at hc
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← hc,
    ← Matrix.mulVec_mulVec, hψ' T hT hTc, Matrix.mulVec_zero]

end FieldMap

end SiteFamily

/-! ### Configurations -/

/-- The configurations of the **one-hole space** `⊕_i V^{ι ∖ {i}}`: the hole `i` (the missing
partner) and the letters of the remaining sites. -/
abbrev HoleIdx (ι V : Type*) : Type _ := Σ i : ι, ({j // j ≠ i} → V)

/-- The configurations of the **full list** with a center: the center letter and the letters of
all sites. -/
abbrev FullIdx (ι V : Type*) : Type _ := V × (ι → V)

/-! ### Sites of the one-hole space and of the full list -/

section Sites

variable (ι V : Type*) [DecidableEq ι]

/-- Site `j` of the one-hole space: absent at the hole (`j = c.1`), otherwise the letter
`c.2 ⟨j, _⟩`; writing changes that letter. -/
def holeLens (j : ι) : TC.Lens (HoleIdx ι V) V where
  get c := if h : j = c.1 then none else some (c.2 ⟨j, h⟩)
  set c v := if h : j = c.1 then c else ⟨c.1, Function.update c.2 ⟨j, h⟩ v⟩

theorem holeLens_get (j : ι) (c : HoleIdx ι V) :
    (holeLens ι V j).get c = if h : j = c.1 then none else some (c.2 ⟨j, h⟩) := rfl

theorem holeLens_set (j : ι) (c : HoleIdx ι V) (v : V) :
    (holeLens ι V j).set c v =
      if h : j = c.1 then c else ⟨c.1, Function.update c.2 ⟨j, h⟩ v⟩ := rfl

theorem holeLens_lawful (j : ι) : (holeLens ι V j).Lawful where
  get_set c v := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_get, holeLens_set]
    · simp [holeLens_get, holeLens_set, h]
  set_set c v v' := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_set]
    · simp [holeLens_set, h]
  set_get c v hc := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_get] at hc
    · simp only [holeLens_get, h, dite_false, Option.some.injEq] at hc
      subst hc
      simp [holeLens_set, h]
  set_of_get_eq_none c v hc := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_set]
    · simp [holeLens_get, h] at hc

theorem holeLens_indep {j j' : ι} (hjj' : j ≠ j') :
    (holeLens ι V j).Indep (holeLens ι V j') where
  get_left_set_right c w := by
    obtain ⟨i, y⟩ := c
    by_cases h' : j' = i
    · subst h'
      simp [holeLens_set]
    · by_cases h : j = i
      · subst h
        simp [holeLens_get, holeLens_set, h']
      · simp [holeLens_get, holeLens_set, h, h', hjj']
  get_right_set_left c v := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_set]
    · by_cases h' : j' = i
      · subst h'
        simp [holeLens_get, holeLens_set, h]
      · simp [holeLens_get, holeLens_set, h, h', Ne.symm hjj']
  set_comm c v w := by
    obtain ⟨i, y⟩ := c
    by_cases h : j = i
    · subst h
      simp [holeLens_set, Ne.symm hjj']
    · by_cases h' : j' = i
      · subst h'
        simp [holeLens_set, h]
      · simp only [holeLens_set, h, h', dite_false]
        rw [Function.update_comm]
        simp [Ne.symm hjj']

/-- The sites of the one-hole space: site `j` is absent at the hole `j`. -/
def holeSites : SiteFamily (HoleIdx ι V) ι V where
  lens := holeLens ι V
  lawful := holeLens_lawful ι V
  indep _ _ h := holeLens_indep ι V h

/-- The sites of the one-hole space next to a spectator `E` (other registers, never touched). -/
def holeSitesE (E : Type*) : SiteFamily (HoleIdx ι V × E) ι V where
  lens j := (holeLens ι V j).fst
  lawful j := (holeLens_lawful ι V j).fst
  indep _ _ h := (holeLens_indep ι V h).fst

/-- The partner sites of the full list next to a spectator `E`: site `j` of `((c, x), e)` is the
letter `x j` (always present); the center `c` and the spectator `e` are not sites. -/
def fullSitesE (E : Type*) : SiteFamily (FullIdx ι V × E) ι V where
  lens j := (((SiteFamily.tensor ι V).lens j).snd (α := V)).fst (β := E)
  lawful j := ((SiteFamily.tensor ι V).lawful j).snd.fst
  indep i j h := ((SiteFamily.tensor ι V).indep i j h).snd.fst

@[simp] theorem holeSites_lens (j : ι) : (holeSites ι V).lens j = holeLens ι V j := rfl

@[simp] theorem holeSitesE_lens (E : Type*) (j : ι) :
    (holeSitesE ι V E).lens j = (holeLens ι V j).fst := rfl

@[simp] theorem fullSitesE_lens (E : Type*) (j : ι) :
    (fullSitesE ι V E).lens j = ((TC.Lens.pi j TC.Lens.whole).snd (α := V)).fst (β := E) := rfl

/-- The slice embedding `c ↦ (c, e)` of a spectator is a field map (letters unchanged). -/
theorem isFieldMap_holeSitesE_mk {E : Type*} (e : E) :
    (holeSites ι V).IsFieldMap (holeSitesE ι V E) id (fun c => (c, e)) where
  get_map _ _ := Option.map_id_apply.symm
  set_map _ _ _ := rfl

/-! ### Sectors -/

variable [Fintype ι] [Fintype V] [DecidableEq V]

/-- The sector `⊕_i 𝒢_a(ι ∖ {i})` of the one-hole space (`t = false`: remaining sites of first
row at most `a`; `t = true`: first column at most `a`). It is `ker N_{a+1}` on all sites: the
(anti)symmetrizers of sets containing the hole vanish on that summand (zero convention). -/
def holeSector (t : Bool) (a : ℕ) : Submodule ℂ (EuclideanSpace ℂ (HoleIdx ι V)) :=
  (holeSites ι V).sector t a Finset.univ

/-- The sector of the one-hole space next to a spectator `E`. -/
def holeSectorE (E : Type*) [Fintype E] [DecidableEq E] (t : Bool) (a : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (HoleIdx ι V × E)) :=
  (holeSitesE ι V E).sector t a Finset.univ

/-- The sector of the full list (all partners of first row, resp. column, at most `a`; the center
and the spectator are not sites). -/
def fullSectorE (E : Type*) [Fintype E] [DecidableEq E] (t : Bool) (a : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (FullIdx ι V × E)) :=
  (fullSitesE ι V E).sector t a Finset.univ

/-! ### The spectator is inert -/

section Spectator

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- Next to a spectator, the (anti)symmetrizer of `T` is `Π_T ⊗ I`. -/
theorem holeSitesE_symProjAt (t : Bool) (T : Finset ι) :
    (holeSitesE ι V E).symProjAt t T = (holeSites ι V).symProjAt t T ⊗ₖ (1 : Matrix E E ℂ) := by
  have hlens : (holeSitesE ι V E).lensOn T = ((holeSites ι V).lensOn T).fst (β := E) := by
    have hwrite : ∀ (l : List T) (c : HoleIdx ι V) (e : E) (g : T → V),
        l.foldr (fun (i : T) p => ((holeSitesE ι V E).lens i).set p (g i)) (c, e) =
          (l.foldr (fun (i : T) c' => ((holeSites ι V).lens i).set c' (g i)) c, e) := by
      intro l c e g
      induction l generalizing c with
      | nil => rfl
      | cons i tl ih =>
        simp only [List.foldr_cons, ih]
        rfl
    have hget : ((holeSitesE ι V E).lensOn T).get =
        (((holeSites ι V).lensOn T).fst (β := E)).get := by
      funext ⟨c, e⟩
      rfl
    have hset : ((holeSitesE ι V E).lensOn T).set =
        (((holeSites ι V).lensOn T).fst (β := E)).set := by
      funext ⟨c, e⟩ g
      simp only [SiteFamily.lensOn, TC.Lens.fst, SiteFamily.writeOn, holeSitesE_lens,
        holeSites_lens]
      split_ifs
      · exact hwrite T.attach.toList c e g
      · rfl
    cases h1 : (holeSitesE ι V E).lensOn T
    cases h2 : ((holeSites ι V).lensOn T).fst (β := E)
    rw [h1, h2] at hget hset
    cases hget
    cases hset
    rfl
  rw [SiteFamily.symProjAt, SiteFamily.symProjAt, hlens, TC.Lens.op_fst]

/-- A vector next to a spectator lies in the sector iff each of its slices does. -/
theorem mem_holeSectorE_iff (t : Bool) (a : ℕ) (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)) :
    ψ ∈ holeSectorE ι V E t a ↔
      ∀ e : E, (WithLp.toLp 2 fun c => ψ (c, e) : EuclideanSpace ℂ (HoleIdx ι V)) ∈
        holeSector ι V t a := by
  have hmul : ∀ (A : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) (v : HoleIdx ι V × E → ℂ)
      (c : HoleIdx ι V) (e : E),
      ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) (c, e) = (A *ᵥ fun c' => v (c', e)) c := by
    intro A v c e
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      simp [Ne.symm he']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [holeSectorE, holeSector, SiteFamily.mem_sector_iff_forall, holeSitesE_symProjAt]
  constructor
  · intro h e T hT hTc
    funext c
    have := congrFun (h T hT hTc) (c, e)
    simpa [hmul] using this
  · intro h T hT hTc
    funext ⟨c, e⟩
    have := congrFun (h e T hT hTc) c
    simpa [hmul] using this

end Spectator

end Sites

/-! ### The transposition sum on the one-hole space -/

section Transpositions

variable (ι V : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-- The sum of the transpositions moving the hole, `h(V†V − I)` (`insertV_gram`). The entry at
`(⟨i, y⟩, ⟨j, z⟩)` is `1` iff `i ≠ j`, the letter of `y` at `j` is the letter of `z` at `i`, and
`y`, `z` agree on the other sites; it is `0` otherwise (in particular on the diagonal blocks). As
an operator, the summand with hole `j` is sent to hole `i` by moving its letter at `i` to `j`. -/
def holeT : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ :=
  Matrix.of fun c d =>
    if h : c.1 = d.1 then 0
    else if c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩ then 1 else 0

theorem holeT_apply (c d : HoleIdx ι V) :
    holeT ι V c d =
      if h : c.1 = d.1 then 0
      else if c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
          ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩ then 1 else 0 :=
  rfl

/-- The transposition sum is Hermitian (a real symmetric `0/1` matrix). -/
theorem holeT_isHermitian : (holeT ι V).IsHermitian := by
  ext c d
  rw [Matrix.conjTranspose_apply, holeT_apply, holeT_apply]
  by_cases h : c.1 = d.1
  · rw [dif_pos h.symm, dif_pos h, star_zero]
  · rw [dif_neg (Ne.symm h), dif_neg h]
    have hiff : (d.2 ⟨c.1, h⟩ = c.2 ⟨d.1, Ne.symm h⟩ ∧
        ∀ (l : ι) (hd : l ≠ d.1) (hc : l ≠ c.1), d.2 ⟨l, hd⟩ = c.2 ⟨l, hc⟩) ↔
      (c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, fun l hc hd => (h2 l hd hc).symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, fun l hd hc => (h2 l hc hd).symm⟩
    by_cases hc : c.2 ⟨d.1, Ne.symm h⟩ = d.2 ⟨c.1, h⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ d.1), c.2 ⟨l, hc⟩ = d.2 ⟨l, hd⟩
    · rw [if_pos (hiff.mpr hc), if_pos hc, star_one]
    · rw [if_neg (mt hiff.mp hc), if_neg hc, star_zero]

end Transpositions

end

end Indefinite.LApp
