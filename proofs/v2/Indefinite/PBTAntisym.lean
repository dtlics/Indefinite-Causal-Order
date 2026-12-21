import Indefinite.LAppPortBound

/-!
# The elementary case `a = 1` of the port bound (`PBTAntisym`)

Tier C module `PBTAntisym` (row `PBTAntisym` of Tier C outline, Part 5.11): the optional
smoke test of the port-based-teleportation track. It proves the content bound at `a = 1`,
`LApp.ContentBoundAt 1` (`contentBoundAt_one`), and hence the first inequality of `eq:portbound`
at `a = 1`, `LApp.PortBoundAt 1` (`portBoundAt_one`, through
`LApp.portBoundAt_of_contentBoundAt`), by an elementary computation without Young diagrams. It
validates the statements `ContentBoundAt` and `PortBoundAt` of `LAppPortBound` early; the general
case is the `PBT*` track (`PBTOneHole`, `PBTPortBound`). It imports only `LAppPortBound`, and no
module imports it.

**Paper.** Appendix C (`sections/locations.tex`), subsection `app:port`, inequality
`eq:portbound`: `‖V‖² ≤ 1 + a/h` on the sectors where the remaining sites have first row at most
`a`. The argument there: an off-diagonal block of `V†V` relabels the hole with factor `1/h`, so
`h(V†V − I)` is the sum `T` of the transpositions that move the missing position, and on each
Young diagram `T` acts by the content of the box added by branching. For `a = 1` the remaining
sites are antisymmetric (the column `(1^{k−1})`); the added box has content `1` (shape
`(2, 1^{k−2})`) or `1 − k` (shape `(1^k)`), both at most `a = 1`.

**Plan.** Tier C outline: Part 5.11 (row `PBTAntisym`: the elementary case `a = 1`,
which validates the `PortBound` statement early), Part 6, X1 (the `a = 1` case is elementary),
Part 3.5 (row `PortBound`). lower-bound appendix outline: Part 3, E1 (the checked elementary special
case: for antisymmetric remaining sites `h(V†V − I) ≅ (I − DJD) ⊗ I`, with eigenvalues `1` and
`1 − k`), `[L6]`, Def B.5; the `LAppYoung*` track of §5.1, re-planned as the `PBT*` track.

## The argument

Let `k = |ι|` and `T = LApp.holeT ι V` (it is `h(V†V − I)` by `LApp.insertV_gram`).

1. **The sector is antisymmetric** (`holeAntisymm_of_mem_holeSector_one`). A vector of
   `holeSector ι V false 1` is killed by the symmetrizer `(1 + swap)/2` of any two remaining sites
   `j ≠ l` of a summand (`holeSites_symProjAt_pair_mulVec_apply`), so exchanging two letters
   changes its sign (`HoleAntisymm`).
2. **`T` moves the hole**: `(T v)(c) = Σ_{j ≠ c.1} v (moveHole c j)` (`holeT_mulVec_apply`).
3. **Two moves.** Moving the hole to `j` and back is the identity (`moveHole_moveHole_self`);
   moving it to `j` and then to a third site `l` is moving it to `l` followed by the exchange of
   the letters at `c.1` and `j` (`moveHole_moveHole`; in `S_k`, `(j l)(c.1 j) = (c.1 j)(c.1 l)`).
   On antisymmetric vectors this gives the quadratic relation `T² = (k − 1) − (k − 2) T`, that is
   `(T − 1)(T + k − 1) = 0` (`holeT_mulVec_holeT_mulVec_of_holeAntisymm`): the eigenvalues are
   the contents `1` and `1 − k`. This is the ordering-free form of `I − DJD`.
4. **The bound.** Hence `‖ψ − T ψ‖² = k (‖ψ‖² − re ⟪ψ, T ψ⟫)`
   (`norm_sub_holeT_sq_of_holeAntisymm`), so `re ⟪ψ, T ψ⟫ ≤ ‖ψ‖²`
   (`re_inner_holeT_le_of_holeAntisymm`; for `k = 0` there is no configuration). This is
   `ContentBoundAt 1`.

## Names (plan → Lean)

| plan | here |
|---|---|
| `ContentBound` at `a = 1` | `contentBoundAt_one : LApp.ContentBoundAt 1` |
| `PortBound` at `a = 1` | `portBoundAt_one : LApp.PortBoundAt 1` |
| antisymmetric remaining sites (`𝒢_1`) | `HoleAntisymm`, `holeAntisymm_of_mem_holeSector_one` |
| eigenvalues `1`, `1 − k` of `h(V†V − I)` (`I − DJD`) | `holeT_mulVec_holeT_mulVec_of_holeAntisymm` |

## Conventions

* Configurations as in `LAppPortBoundA`: `c : LApp.HoleIdx ι V = Σ i, ({j // j ≠ i} → V)`, the
  hole `c.1` and the letters `c.2` of the remaining sites. The helpers `moveHole c j` (hole `j` by
  definition) and `swapLetters c j l` (hole `c.1` by definition) are total and never put a `dite`
  around a `Sigma.mk`, so their compositions are compared with `Sigma.ext rfl` and no `HEq`
  juggling. They and the small lemmas about them live in `Indefinite.PBT.PBTAntisymAux`.
* Vectors are functions `LApp.HoleIdx ι V → ℂ` with `*ᵥ` for the algebra (steps 1–3), and
  `EuclideanSpace ℂ (LApp.HoleIdx ι V)` with `Matrix.toEuclideanLin` for the norms (step 4), linked
  by `WithLp.ofLp` (`Matrix.toLpLin_apply`).
* No hypothesis is needed for the edge cases: `k = 0` (no configuration), `k = 1` (`T = 0`),
  `k = 2` (every vector lies in the sector, and `T² = 1`), `|V| < k − 1` (the sector is `0`). The
  instance `[Nonempty V]` of `ContentBoundAt` is not used.

## Proof routes

The proof uses `LAppSymSectors` and `LAppPortBound` and proceeds through the
following four lemmas.

* `holeSites_symProjAt_pair_mulVec_apply`: put `T = {j, l}` (`Finset.card_pair hjl`). By
  definition `symProjAt false T = (lensOn T).op (symMat false)`, and
  `symMat false = (2!)⁻¹ • Σ_σ wordMat σ` (`LApp.SiteFamily.twist_false`).
  `op_mulVec_apply_of_get` (with `LApp.SiteFamily.lensOn_lawful` and `holeSites_lensOn_get`, the
  value `g` of `c`), `LApp.SiteFamily.wordMat_apply` and `Finset.sum_ite_eq` give
  `(2!)⁻¹ Σ_σ v ((lensOn T).set c (g ∘ σ))`. The permutations of the two-element `T` are `1` and
  `τ = Equiv.swap ⟨j, _⟩ ⟨l, _⟩` (`Finset.eq_of_subset_of_card_le`, `Fintype.card_perm`). Then
  `set c g = c` (`TC.Lens.Lawful.set_get`) and `set c (g ∘ τ) = swapLetters c j l` by
  `holeIdx_eq_of_get`: on the sites of `T` by `TC.Lens.Lawful.get_set` and
  `LApp.SiteFamily.lensOn_get_eq_some_iff`; on the other sites by
  `LApp.SiteFamily.lensOn_indep_of` (from `(LApp.holeSites ι V).indep`) and
  `TC.Lens.Indep.get_right_set_left`; compare with `swapLetters_snd_of_ne`.
* `holeT_mulVec_apply`: `Matrix.mulVec`, `dotProduct`, `Fintype.sum_sigma`. The block of the hole
  `c.1` vanishes (`LApp.holeT_apply`, `dif_pos rfl`). For `j ≠ c.1` the entry at `(c, ⟨j, z⟩)` is
  `1` iff `z = (moveHole c j).2` (funext with `moveHole_snd_of_eq`, `moveHole_snd_of_ne`), so the
  inner sum is `v (moveHole c j)` (`Fintype.sum_eq_single`); finish with `Finset.sum_ite`,
  `Finset.filter_ne'`.
* `holeT_mulVec_holeT_mulVec_of_holeAntisymm`: `funext c`; `holeT_mulVec_apply` twice
  (`moveHole_fst`). For `j ∈ univ.erase c.1` the old hole `c.1` lies in `univ.erase j`; split it
  off (`Finset.add_sum_erase`): its term is `v c` (`moveHole_moveHole_self`). For
  `l ∈ (univ.erase j).erase c.1`, `v (moveHole (moveHole c j) l) = -v (moveHole c l)`
  (`moveHole_moveHole`, then `hv (moveHole c l) c.1 j`). With `E = univ.erase c.1` and
  `S = Σ_{l ∈ E} v (moveHole c l) = (T v) c`: `(univ.erase j).erase c.1 = E.erase j`
  (`Finset.erase_right_comm`) and `Σ_{l ∈ E.erase j} = S − v (moveHole c j)`
  (`Finset.sum_erase_eq_sub`), so the total is `|E| • v c − (|E| • S − S)` with `|E| = k − 1`
  (`Finset.card_erase_of_mem`, `k ≥ 1` since `c.1 : ι`; `Nat.cast_sub`).
* `norm_sub_holeT_sq_of_holeAntisymm`: `norm_sub_sq`; `‖T ψ‖² = re ⟪T ψ, T ψ⟫ = re ⟪ψ, T (T ψ)⟫`
  (`LApp.holeT_isHermitian`, `Matrix.isSymmetric_toEuclideanLin_iff`); the relation
  `T (T ψ) = (k − 1) • ψ − (k − 2) • T ψ` (`holeT_mulVec_holeT_mulVec_of_holeAntisymm` under
  `WithLp.ofLp`, `Matrix.toLpLin_apply`, `PiLp.ext`); `inner_sub_right`, `inner_smul_right`,
  `inner_self_eq_norm_sq_to_K`; real parts of real multiples (`Complex.mul_re`,
  `Complex.natCast_re`, `Complex.natCast_im`), then `ring`.
-/

namespace Indefinite.PBT

open Matrix

noncomputable section

namespace PBTAntisymAux

/-! ### Moves of the hole and of the letters -/

section Moves

variable {ι V : Type*} [DecidableEq ι]

/-- Move the hole of `c` to the site `j`: the letter of `c` at `j` moves to the old hole `c.1`,
the other letters stay. The new hole is `j` by definition (`moveHole_fst`); for `j = c.1` this is
`c` again. -/
def moveHole (c : LApp.HoleIdx ι V) (j : ι) : LApp.HoleIdx ι V :=
  ⟨j, fun m => if h : m.1 = c.1 then c.2 ⟨j, fun hj => m.2 (h.trans hj.symm)⟩
    else c.2 ⟨m.1, h⟩⟩

/-- Exchange the letters of `c` at the sites `j` and `l`; the hole stays at `c.1` by definition
(`swapLetters_fst`). Only sites `j, l` different from the hole are used; if one of them is the
hole, a letter that would move into the hole stays in place. -/
def swapLetters (c : LApp.HoleIdx ι V) (j l : ι) : LApp.HoleIdx ι V :=
  ⟨c.1, fun m => if h : Equiv.swap j l m.1 = c.1 then c.2 m
    else c.2 ⟨Equiv.swap j l m.1, h⟩⟩

@[simp] theorem moveHole_fst (c : LApp.HoleIdx ι V) (j : ι) : (moveHole c j).1 = j := rfl

@[simp] theorem swapLetters_fst (c : LApp.HoleIdx ι V) (j l : ι) :
    (swapLetters c j l).1 = c.1 := rfl

/-- At the old hole `c.1`, `moveHole c j` carries the letter of `c` at `j`. -/
theorem moveHole_snd_of_eq (c : LApp.HoleIdx ι V) (j : ι) (m : {x // x ≠ j}) (hm : m.1 = c.1) :
    (moveHole c j).2 m = c.2 ⟨j, fun hj => m.2 (hm.trans hj.symm)⟩ :=
  dif_pos hm

/-- Away from the old hole, `moveHole c j` keeps the letters of `c`. -/
theorem moveHole_snd_of_ne (c : LApp.HoleIdx ι V) (j : ι) (m : {x // x ≠ j}) (hm : m.1 ≠ c.1) :
    (moveHole c j).2 m = c.2 ⟨m.1, hm⟩ :=
  dif_neg hm

/-- The letter of `swapLetters c j l` at a site `m` is the letter of `c` at `swap j l m` (when that
site is not the hole). -/
theorem swapLetters_snd_of_ne (c : LApp.HoleIdx ι V) (j l : ι) (m : {x // x ≠ c.1})
    (h : Equiv.swap j l m.1 ≠ c.1) :
    (swapLetters c j l).2 m = c.2 ⟨Equiv.swap j l m.1, h⟩ :=
  dif_neg h

/-- Moving the hole to `j` and back to the old hole `c.1` gives `c` back. -/
theorem moveHole_moveHole_self (c : LApp.HoleIdx ι V) (j : ι) :
    moveHole (moveHole c j) c.1 = c := by
  refine Sigma.ext rfl (heq_of_eq (funext fun m => ?_))
  by_cases hm : m.1 = j
  · have hcj : c.1 ≠ j := fun h => m.2 (hm.trans h.symm)
    calc (moveHole (moveHole c j) c.1).2 m = (moveHole c j).2 ⟨c.1, hcj⟩ :=
          moveHole_snd_of_eq (moveHole c j) c.1 m hm
      _ = c.2 ⟨j, hcj.symm⟩ := moveHole_snd_of_eq c j ⟨c.1, hcj⟩ rfl
      _ = c.2 m := congrArg c.2 (Subtype.ext hm.symm)
  · calc (moveHole (moveHole c j) c.1).2 m = (moveHole c j).2 ⟨m.1, hm⟩ :=
          moveHole_snd_of_ne (moveHole c j) c.1 m hm
      _ = c.2 m := moveHole_snd_of_ne c j ⟨m.1, hm⟩ m.2

/-- **Two moves of the hole.** Moving the hole to `j` and then to a third site `l` is moving it to
`l` directly, followed by the exchange of the letters at the old hole `c.1` and at `j` (in `S_k`:
`(j l)(c.1 j) = (c.1 j)(c.1 l)`, a transposition of two remaining sites of the hole `l`). -/
theorem moveHole_moveHole (c : LApp.HoleIdx ι V) {j l : ι} (hj : j ≠ c.1) (hl : l ≠ c.1)
    (hlj : l ≠ j) : moveHole (moveHole c j) l = swapLetters (moveHole c l) c.1 j := by
  refine Sigma.ext rfl (heq_of_eq (funext fun m => ?_))
  have hs : Equiv.swap c.1 j m.1 ≠ l := by
    rw [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hl hlj]
    exact m.2
  refine Eq.trans ?_ (swapLetters_snd_of_ne (moveHole c l) c.1 j m hs).symm
  by_cases hmj : m.1 = j
  · have h1 : Equiv.swap c.1 j m.1 = c.1 := by rw [hmj, Equiv.swap_apply_right]
    calc (moveHole (moveHole c j) l).2 m = (moveHole c j).2 ⟨l, hlj⟩ :=
          moveHole_snd_of_eq (moveHole c j) l m hmj
      _ = c.2 ⟨l, hl⟩ := moveHole_snd_of_ne c j ⟨l, hlj⟩ hl
      _ = (moveHole c l).2 ⟨Equiv.swap c.1 j m.1, hs⟩ :=
          (moveHole_snd_of_eq c l ⟨Equiv.swap c.1 j m.1, hs⟩ h1).symm
  · by_cases hmc : m.1 = c.1
    · have h1 : Equiv.swap c.1 j m.1 = j := by rw [hmc, Equiv.swap_apply_left]
      calc (moveHole (moveHole c j) l).2 m = (moveHole c j).2 ⟨m.1, hmj⟩ :=
            moveHole_snd_of_ne (moveHole c j) l m hmj
        _ = c.2 ⟨j, hj⟩ := moveHole_snd_of_eq c j ⟨m.1, hmj⟩ hmc
        _ = c.2 ⟨Equiv.swap c.1 j m.1, h1.trans_ne hj⟩ := congrArg c.2 (Subtype.ext h1.symm)
        _ = (moveHole c l).2 ⟨Equiv.swap c.1 j m.1, hs⟩ :=
            (moveHole_snd_of_ne c l ⟨Equiv.swap c.1 j m.1, hs⟩ (h1.trans_ne hj)).symm
    · have h1 : Equiv.swap c.1 j m.1 = m.1 := Equiv.swap_apply_of_ne_of_ne hmc hmj
      calc (moveHole (moveHole c j) l).2 m = (moveHole c j).2 ⟨m.1, hmj⟩ :=
            moveHole_snd_of_ne (moveHole c j) l m hmj
        _ = c.2 ⟨m.1, hmc⟩ := moveHole_snd_of_ne c j ⟨m.1, hmj⟩ hmc
        _ = c.2 ⟨Equiv.swap c.1 j m.1, h1.trans_ne hmc⟩ := congrArg c.2 (Subtype.ext h1.symm)
        _ = (moveHole c l).2 ⟨Equiv.swap c.1 j m.1, hs⟩ :=
            (moveHole_snd_of_ne c l ⟨Equiv.swap c.1 j m.1, hs⟩ (h1.trans_ne hmc)).symm

/-- A configuration of the one-hole space is determined by the values of all site fields (the
hole is the only absent site). -/
theorem holeIdx_eq_of_get {c d : LApp.HoleIdx ι V}
    (h : ∀ m : ι, (LApp.holeLens ι V m).get c = (LApp.holeLens ι V m).get d) : c = d := by
  obtain ⟨i, y⟩ := c
  obtain ⟨i', z⟩ := d
  have hi : i = i' := by
    by_contra hne
    have h0 := h i
    rw [LApp.holeLens_get, LApp.holeLens_get, dif_pos rfl, dif_neg hne] at h0
    exact Option.some_ne_none _ h0.symm
  subst hi
  refine congrArg (Sigma.mk i) (funext fun m => ?_)
  have h1 := h m.1
  rw [LApp.holeLens_get, LApp.holeLens_get, dif_neg m.2, dif_neg m.2] at h1
  exact Option.some.inj h1

/-- On a configuration whose hole is not in `T`, the joint field of the sites of `T` carries the
letters of these sites. -/
theorem holeSites_lensOn_get {T : Finset ι} {c : LApp.HoleIdx ι V} (hc : c.1 ∉ T) :
    ((LApp.holeSites ι V).lensOn T).get c =
      some fun s => c.2 ⟨s.1, fun h => hc (h ▸ s.2)⟩ := by
  rw [LApp.SiteFamily.lensOn_get_eq_some_iff]
  intro s
  rw [LApp.holeSites_lens, LApp.holeLens_get]
  exact dif_neg fun (h : (s : ι) = c.1) => hc (h ▸ s.2)

end Moves

/-! ### Operators applied to vectors -/

section LensOp

variable {α W : Type*} [Fintype α] [DecidableEq α] [Fintype W]

/-- Row expansion of a field operator applied to a vector: on a configuration `a` carrying the
value `w`, `(ℓ.op A *ᵥ v) a = Σ_{w'} A w w' · v (ℓ.set a w')`. -/
theorem op_mulVec_apply_of_get {ℓ : TC.Lens α W} (hℓ : ℓ.Lawful) {a : α} {w : W}
    (ha : ℓ.get a = some w) (A : Matrix W W ℂ) (v : α → ℂ) :
    (ℓ.op A *ᵥ v) a = ∑ w' : W, A w w' * v (ℓ.set a w') := by
  have h := TC.Lens.op_mul_apply_of_get hℓ ha A (Matrix.of fun a' (_ : α) => v a') a
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  exact h

end LensOp

section Ops

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- **The symmetrizer of two remaining sites.** For two sites `j ≠ l` other than the hole of `c`,
`(Π^{sym}_{{j,l}} v)(c) = (v c + v (swapLetters c j l)) / 2`. -/
theorem holeSites_symProjAt_pair_mulVec_apply (v : LApp.HoleIdx ι V → ℂ) (c : LApp.HoleIdx ι V)
    {j l : ι} (hjl : j ≠ l) (hj : j ≠ c.1) (hl : l ≠ c.1) :
    ((LApp.holeSites ι V).symProjAt false {j, l} *ᵥ v) c = (v c + v (swapLetters c j l)) / 2 := by
  set T : Finset ι := {j, l}
  have hcT : c.1 ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hj.symm, hl.symm⟩
  have hTcard : T.card = 2 := Finset.card_pair hjl
  let g : T → V := fun s => c.2 ⟨s.1, fun h => hcT (h ▸ s.2)⟩
  have hget : ((LApp.holeSites ι V).lensOn T).get c = some g := holeSites_lensOn_get hcT
  have hlaw := (LApp.holeSites ι V).lensOn_lawful T
  change (((LApp.holeSites ι V).lensOn T).op (LApp.SiteFamily.symMat false) *ᵥ v) c = _
  rw [op_mulVec_apply_of_get hlaw hget]
  have hfact : ((Fintype.card T).factorial : ℂ) = 2 := by
    rw [Fintype.card_coe, hTcard]
    norm_num
  have hstep1 :
      (∑ g' : T → V, LApp.SiteFamily.symMat false g g' *
          v (((LApp.holeSites ι V).lensOn T).set c g')) =
        (2 : ℂ)⁻¹ * ∑ σ : Equiv.Perm T, v (((LApp.holeSites ι V).lensOn T).set c (g ∘ σ)) := by
    calc
      (∑ g' : T → V, LApp.SiteFamily.symMat false g g' *
          v (((LApp.holeSites ι V).lensOn T).set c g'))
        = ∑ g' : T → V,
            ((2 : ℂ)⁻¹ * ∑ σ : Equiv.Perm T, if g ∘ σ = g' then (1 : ℂ) else 0) *
              v (((LApp.holeSites ι V).lensOn T).set c g') := by
            refine Finset.sum_congr rfl fun g' _ => ?_
            simp only [LApp.SiteFamily.symMat, hfact, Matrix.smul_apply, Matrix.sum_apply,
              LApp.SiteFamily.twist_false, one_smul, LApp.SiteFamily.wordMat_apply, smul_eq_mul]
      _ = (2 : ℂ)⁻¹ * ∑ g' : T → V, ∑ σ : Equiv.Perm T,
            (if g ∘ σ = g' then (1 : ℂ) else 0) *
              v (((LApp.holeSites ι V).lensOn T).set c g') := by
            simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ = (2 : ℂ)⁻¹ * ∑ σ : Equiv.Perm T, ∑ g' : T → V,
            (if g ∘ σ = g' then v (((LApp.holeSites ι V).lensOn T).set c g') else 0) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun g' _ => ?_
            split_ifs <;> simp
      _ = (2 : ℂ)⁻¹ * ∑ σ : Equiv.Perm T, v (((LApp.holeSites ι V).lensOn T).set c (g ∘ σ)) := by
            congr 1
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [hstep1]
  let j' : T := ⟨j, Finset.mem_insert_self j {l}⟩
  let l' : T := ⟨l, Finset.mem_insert_of_mem (Finset.mem_singleton_self l)⟩
  have hj'l' : j' ≠ l' := fun h => hjl (congrArg Subtype.val h)
  let τ : Equiv.Perm T := Equiv.swap j' l'
  have h1τ : (1 : Equiv.Perm T) ≠ τ := by
    intro h
    have h' := congrFun (congrArg DFunLike.coe h) j'
    simp only [Equiv.Perm.coe_one, id_eq, τ, Equiv.swap_apply_left] at h'
    exact hj'l' h'
  have huniv : ({1, τ} : Finset (Equiv.Perm T)) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hTcard, Finset.card_pair h1τ]
    norm_num
  rw [← huniv, Finset.sum_pair h1τ]
  have hset1 : ((LApp.holeSites ι V).lensOn T).set c (g ∘ (1 : Equiv.Perm T)) = c := by
    have h1 : g ∘ (1 : Equiv.Perm T) = g := funext fun s => congrArg g (Equiv.Perm.one_apply s)
    rw [h1]
    exact hlaw.set_get c g hget
  have hsetτ : ((LApp.holeSites ι V).lensOn T).set c (g ∘ τ) = swapLetters c j l := by
    refine holeIdx_eq_of_get fun m => ?_
    have hget_sw : (LApp.holeLens ι V m).get (swapLetters c j l) =
        if h : m = c.1 then none else some ((swapLetters c j l).2 ⟨m, h⟩) := rfl
    by_cases hm : m ∈ T
    · have hgetτ : ((LApp.holeSites ι V).lensOn T).get
          (((LApp.holeSites ι V).lensOn T).set c (g ∘ τ)) = some (g ∘ τ) := by
        rw [hlaw.get_set, hget, Option.map_some]
      have hm' := ((LApp.holeSites ι V).lensOn_get_eq_some_iff).mp hgetτ ⟨m, hm⟩
      rw [LApp.holeSites_lens] at hm'
      rw [hm']
      have hmc : m ≠ c.1 := fun h => hcT (h ▸ hm)
      rw [hget_sw, dif_neg hmc]
      rcases Finset.mem_insert.mp hm with hmj | hml
      · have hτm : τ ⟨m, hm⟩ = l' := by
          rw [show (⟨m, hm⟩ : T) = j' from Subtype.ext hmj]
          exact Equiv.swap_apply_left j' l'
        have hsw_eq : Equiv.swap j l m = l := by rw [hmj, Equiv.swap_apply_left]
        have hsw : Equiv.swap j l m ≠ c.1 := hsw_eq.trans_ne hl
        refine congrArg some (Eq.trans ?_ (swapLetters_snd_of_ne c j l ⟨m, hmc⟩ hsw).symm)
        simp only [Function.comp_apply, hτm, g, l']
        exact congrArg c.2 (Subtype.ext hsw_eq.symm)
      · have hml' : m = l := Finset.mem_singleton.mp hml
        have hτm : τ ⟨m, hm⟩ = j' := by
          rw [show (⟨m, hm⟩ : T) = l' from Subtype.ext hml']
          exact Equiv.swap_apply_right j' l'
        have hsw_eq : Equiv.swap j l m = j := by rw [hml', Equiv.swap_apply_right]
        have hsw : Equiv.swap j l m ≠ c.1 := hsw_eq.trans_ne hj
        refine congrArg some (Eq.trans ?_ (swapLetters_snd_of_ne c j l ⟨m, hmc⟩ hsw).symm)
        simp only [Function.comp_apply, hτm, g, j']
        exact congrArg c.2 (Subtype.ext hsw_eq.symm)
    · have hindep : ((LApp.holeSites ι V).lensOn T).Indep (LApp.holeLens ι V m) :=
        (LApp.holeSites ι V).lensOn_indep_of fun i hi =>
          (LApp.holeSites ι V).indep i m fun h => hm (h ▸ hi)
      rw [hindep.get_right_set_left]
      have hmj : m ≠ j := fun h => hm (h ▸ Finset.mem_insert_self j {l})
      have hml : m ≠ l := fun h => hm (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
      have hsw_eq : Equiv.swap j l m = m := Equiv.swap_apply_of_ne_of_ne hmj hml
      by_cases hmc : m = c.1
      · rw [LApp.holeLens_get, hget_sw, dif_pos hmc, dif_pos hmc]
      · have hsw_ne : Equiv.swap j l m ≠ c.1 := hsw_eq.trans_ne hmc
        rw [LApp.holeLens_get, hget_sw, dif_neg hmc, dif_neg hmc]
        refine congrArg some (Eq.trans ?_ (swapLetters_snd_of_ne c j l ⟨m, hmc⟩ hsw_ne).symm)
        exact congrArg c.2 (Subtype.ext hsw_eq.symm)
  rw [hset1, hsetτ]
  ring

/-- **`T` moves the hole**: `(T v)(c) = Σ_{j ≠ c.1} v (moveHole c j)`. -/
theorem holeT_mulVec_apply (v : LApp.HoleIdx ι V → ℂ) (c : LApp.HoleIdx ι V) :
    (LApp.holeT ι V *ᵥ v) c = ∑ j ∈ Finset.univ.erase c.1, v (moveHole c j) := by
  change ∑ d : LApp.HoleIdx ι V, LApp.holeT ι V c d * v d = _
  rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ c.1)]
  have hdiag : ∑ z : {x // x ≠ c.1} → V, LApp.holeT ι V c ⟨c.1, z⟩ * v ⟨c.1, z⟩ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [LApp.holeT_apply, dif_pos rfl, zero_mul]
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjc : c.1 ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hiff : ∀ z : {x // x ≠ j} → V,
      (c.2 ⟨j, hjc.symm⟩ = z ⟨c.1, hjc⟩ ∧
        ∀ (l : ι) (hc : l ≠ c.1) (hd : l ≠ j), c.2 ⟨l, hc⟩ = z ⟨l, hd⟩) ↔
      z = (moveHole c j).2 := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      funext m
      by_cases hm : m.1 = c.1
      · rw [moveHole_snd_of_eq c j m hm]
        calc z m = z ⟨c.1, hjc⟩ := congrArg z (Subtype.ext hm)
          _ = c.2 ⟨j, hjc.symm⟩ := h1.symm
          _ = c.2 ⟨j, _⟩ := congrArg c.2 (Subtype.ext rfl)
      · rw [moveHole_snd_of_ne c j m hm]
        exact (h2 m.1 hm m.2).symm
    · rintro rfl
      refine ⟨?_, fun l hc hd => (moveHole_snd_of_ne c j ⟨l, hd⟩ hc).symm⟩
      rw [moveHole_snd_of_eq c j ⟨c.1, hjc⟩ rfl]
  let z₀ : {x // x ≠ j} → V := (moveHole c j).2
  rw [Finset.sum_eq_single z₀]
  · rw [LApp.holeT_apply, dif_neg hjc, if_pos ((hiff z₀).mpr rfl), one_mul]
    rfl
  · intro z _ hz
    rw [LApp.holeT_apply, dif_neg hjc, if_neg (fun h => hz ((hiff z).mp h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ z₀) h

end Ops

end PBTAntisymAux

open PBTAntisymAux

/-! ### Antisymmetric vectors and the quadratic relation -/

section Antisym

variable {ι V : Type*} [DecidableEq ι]

/-- `v` is **antisymmetric in the remaining sites** of every summand of the one-hole space:
exchanging the letters at two sites other than the hole changes its sign. Every vector of the
sector of first row at most `1` has this property (`holeAntisymm_of_mem_holeSector_one`). -/
def HoleAntisymm (v : LApp.HoleIdx ι V → ℂ) : Prop :=
  ∀ (c : LApp.HoleIdx ι V) (j l : ι), j ≠ l → j ≠ c.1 → l ≠ c.1 → v (swapLetters c j l) = -v c

variable [Fintype ι] [Fintype V] [DecidableEq V]

/-- **The sector `𝒢_1` is antisymmetric.** A vector of the one-hole sector of first row at most
`1` is killed by the symmetrizer of any two remaining sites, so it changes sign when two letters
are exchanged. -/
theorem holeAntisymm_of_mem_holeSector_one {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)}
    (hψ : ψ ∈ LApp.holeSector ι V false 1) : HoleAntisymm (WithLp.ofLp ψ) := by
  intro c j l hjl hj hl
  have h0 := ((LApp.holeSites ι V).mem_sector_iff_forall false 1 Finset.univ ψ).1 hψ {j, l}
    (Finset.subset_univ _) (Finset.card_pair hjl)
  have h1 := congrFun h0 c
  rw [holeSites_symProjAt_pair_mulVec_apply _ c hjl hj hl, Pi.zero_apply] at h1
  linear_combination 2 * h1

/-- **The quadratic relation** (the elementary case of the content theory): on antisymmetric
vectors, `T² = (k − 1) − (k − 2) T` with `k = |ι|`, that is `(T − 1)(T + k − 1) = 0`; the
eigenvalues of `T` there are `1` and `1 − k`. -/
theorem holeT_mulVec_holeT_mulVec_of_holeAntisymm {v : LApp.HoleIdx ι V → ℂ}
    (hv : HoleAntisymm v) :
    LApp.holeT ι V *ᵥ (LApp.holeT ι V *ᵥ v) =
      ((Fintype.card ι : ℂ) - 1) • v - ((Fintype.card ι : ℂ) - 2) • (LApp.holeT ι V *ᵥ v) := by
  funext c
  set E : Finset ι := Finset.univ.erase c.1
  set S : ℂ := ∑ j ∈ E, v (moveHole c j)
  have hTv : (LApp.holeT ι V *ᵥ v) c = S := holeT_mulVec_apply v c
  have hEcard : (E.card : ℂ) = (Fintype.card ι : ℂ) - 1 := by
    have hk : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨c.1⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ c.1), Finset.card_univ, Nat.cast_sub hk,
      Nat.cast_one]
  have hLHS : (LApp.holeT ι V *ᵥ (LApp.holeT ι V *ᵥ v)) c =
      (E.card : ℂ) * v c - ((E.card : ℂ) * S - S) := by
    rw [holeT_mulVec_apply]
    have hinner : ∀ j ∈ E,
        (LApp.holeT ι V *ᵥ v) (moveHole c j) = v c - (S - v (moveHole c j)) := by
      intro j hj
      have hjc : j ≠ c.1 := Finset.ne_of_mem_erase hj
      rw [holeT_mulVec_apply, moveHole_fst]
      have hc_mem : c.1 ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hjc.symm, Finset.mem_univ c.1⟩
      rw [← Finset.add_sum_erase _ _ hc_mem, moveHole_moveHole_self]
      have herase : (Finset.univ.erase j).erase c.1 = E.erase j := Finset.erase_right_comm
      rw [herase]
      have hneg : ∑ l ∈ E.erase j, v (moveHole (moveHole c j) l) =
          -(∑ l ∈ E.erase j, v (moveHole c l)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hlc : l ≠ c.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        rw [moveHole_moveHole c hjc hlc hlj]
        exact hv (moveHole c l) c.1 j hjc.symm hlc.symm hlj.symm
      rw [hneg, Finset.sum_erase_eq_sub hj]
      ring
    calc
      ∑ j ∈ E, (LApp.holeT ι V *ᵥ v) (moveHole c j)
        = ∑ j ∈ E, (v c - (S - v (moveHole c j))) := Finset.sum_congr rfl hinner
      _ = ∑ j ∈ E, v c - (∑ j ∈ E, S - ∑ j ∈ E, v (moveHole c j)) := by
            simp only [Finset.sum_sub_distrib]
      _ = (E.card : ℂ) * v c - ((E.card : ℂ) * S - S) := by
            simp only [Finset.sum_const, nsmul_eq_mul, S]
  rw [hLHS, hEcard]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hTv]
  ring

/-- **The norm identity**: for antisymmetric `ψ`,
`‖ψ − T ψ‖² = k (‖ψ‖² − re ⟪ψ, T ψ⟫)` with `k = |ι|`. -/
theorem norm_sub_holeT_sq_of_holeAntisymm {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)}
    (hψ : HoleAntisymm (WithLp.ofLp ψ)) :
    ‖ψ - Matrix.toEuclideanLin (LApp.holeT ι V) ψ‖ ^ 2 =
      (Fintype.card ι : ℝ) *
        (‖ψ‖ ^ 2 - (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re) := by
  set Tψ := Matrix.toEuclideanLin (LApp.holeT ι V) ψ
  have hTT : Matrix.toEuclideanLin (LApp.holeT ι V) Tψ =
      ((Fintype.card ι : ℂ) - 1) • ψ - ((Fintype.card ι : ℂ) - 2) • Tψ := by
    apply PiLp.ext
    intro c
    have h0 := congrFun (holeT_mulVec_holeT_mulVec_of_holeAntisymm hψ) c
    simpa [Tψ, Matrix.toLpLin_apply] using h0
  have hsymm : (Matrix.toEuclideanLin (LApp.holeT ι V)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (LApp.holeT_isHermitian ι V)
  have hself : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  have hselfT : (inner ℂ Tψ Tψ).re = ‖Tψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Tψ
  have hnorm_Tψ : ‖Tψ‖ ^ 2 =
      ((Fintype.card ι : ℝ) - 1) * ‖ψ‖ ^ 2 -
        ((Fintype.card ι : ℝ) - 2) * (inner ℂ ψ Tψ).re := by
    calc
      ‖Tψ‖ ^ 2 = (inner ℂ Tψ Tψ).re := hselfT.symm
      _ = (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) Tψ)).re :=
            congrArg Complex.re (hsymm ψ Tψ)
      _ = (inner ℂ ψ (((Fintype.card ι : ℂ) - 1) • ψ -
            ((Fintype.card ι : ℂ) - 2) • Tψ)).re := by
            rw [hTT]
      _ = (((Fintype.card ι : ℂ) - 1) * inner ℂ ψ ψ -
            ((Fintype.card ι : ℂ) - 2) * inner ℂ ψ Tψ).re := by
            rw [inner_sub_right, inner_smul_right, inner_smul_right]
      _ = ((Fintype.card ι : ℝ) - 1) * (inner ℂ ψ ψ).re -
            ((Fintype.card ι : ℝ) - 2) * (inner ℂ ψ Tψ).re := by
            simp [Complex.mul_re]
      _ = ((Fintype.card ι : ℝ) - 1) * ‖ψ‖ ^ 2 -
            ((Fintype.card ι : ℝ) - 2) * (inner ℂ ψ Tψ).re := by
            rw [hself]
  rw [norm_sub_sq (𝕜 := ℂ) ψ Tψ]
  change ‖ψ‖ ^ 2 - 2 * (inner ℂ ψ Tψ).re + ‖Tψ‖ ^ 2 = _
  rw [hnorm_Tψ]
  ring

/-- **The content bound on antisymmetric vectors**: `re ⟪ψ, T ψ⟫ ≤ ‖ψ‖²`. -/
theorem re_inner_holeT_le_of_holeAntisymm {ψ : EuclideanSpace ℂ (LApp.HoleIdx ι V)}
    (hψ : HoleAntisymm (WithLp.ofLp ψ)) :
    (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re ≤ ‖ψ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk | hk
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    have hψ0 : ψ = 0 := PiLp.ext fun c => (IsEmpty.false c.1).elim
    simp [hψ0]
  · have hk' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hk
    have h2 : 0 ≤ (Fintype.card ι : ℝ) *
        (‖ψ‖ ^ 2 - (inner ℂ ψ (Matrix.toEuclideanLin (LApp.holeT ι V) ψ)).re) := by
      rw [← norm_sub_holeT_sq_of_holeAntisymm hψ]
      exact sq_nonneg _
    have h3 := (mul_nonneg_iff_of_pos_left hk').mp h2
    linarith

end Antisym

/-! ### The case `a = 1` of `ContentBound` and `PortBound` -/

/-- **`ContentBound` at `a = 1`** (E1, the elementary case): on the one-hole sector of first row
at most `1`, `re ⟪ψ, T ψ⟫ ≤ ‖ψ‖²`. -/
theorem contentBoundAt_one : LApp.ContentBoundAt 1 := by
  intro ι V _ _ _ _ _ ψ hψ
  exact (re_inner_holeT_le_of_holeAntisymm (holeAntisymm_of_mem_holeSector_one hψ)).trans_eq
    (by simp)

/-- **`PortBound` at `a = 1`** (the first inequality of `eq:portbound` for antisymmetric remaining
sites): `‖V ψ‖² ≤ (1 + 1/h) ‖ψ‖²`, for every list of sites, letters and spectator. -/
theorem portBoundAt_one : LApp.PortBoundAt 1 :=
  LApp.portBoundAt_of_contentBoundAt contentBoundAt_one

end

end Indefinite.PBT
