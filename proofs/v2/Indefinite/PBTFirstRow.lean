import Indefinite.PBTContentVectors2
import Indefinite.LAppSymSectors

/-!
# PBT track: the sectors `ker N_{a+1}` contain only shapes with `α₁ ≤ a` (module `PBTFirstRow`)

* **Plan.** Tier C outline, Part 5.11, row `PBTFirstRow` ("`ker N_{a+1}` contains only
  shapes with `α₁ ≤ a`; the column version for antisymmetrisers"), for the external results X1
  (one-sided port-based-teleportation spectrum, `PortBound`) and X2 (two-sided,
  `PortBoundTwoSided`) of Part 6, along the Okounkov–Vershik route; P25 (the sectors are
  `ker N_{a+1}`, without Schur–Weyl duality).  It replaces `LAppPieriFirstRow` of the `LAppYoung*`
  track (lower-bound appendix outline, Part 3, E1, requirement (R4): "`λ₁ ≤ a` iff the isotypic
  component is killed by all `(a+1)`-site symmetrizers").  The port bound needs only one
  direction, proved here: the vectors killed by all `(a + 1)`-site symmetrizers lie in the shapes
  with `λ₁ ≤ a`.  The converse is not stated.  The sectors are those of Def B.5
  (`N_a = Σ_{|S| = a} Π^{sym}_S ⊗ I`, `𝒢_a = ker N_{a+1}`, `𝒢'_{a'}` with antisymmetrizers), as in
  `LAppSymSectors`.  Imports only `PBTContentVectors2` and `LAppSymSectors`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection `app:port`.  The bound
  `eq:portbound` holds on the sectors "where the remaining sites have Young diagrams of first row
  at most `a` and first column at most `a'`"; the argument before `eq:rows` is that a first row
  longer than `a` makes some set of sites symmetric, and that "the antisymmetrizers do the same for
  the first column".  Made precise: a Young diagram with first row longer than `a` has a standard
  tableau whose first `a + 1` entries fill the first row.  Its Gelfand–Tsetlin vectors are
  symmetric in the first `a + 1` sites, so the symmetrizer of these sites fixes them, while on the
  sector it is zero.  Hence such a shape does not occur in the sector.

## Main results

For a representation `ρ` of `S_n` on a complex vector space `E`:

* `firstSites n m`, the sites `{0, …, m − 1}`; `IsSymOn ρ t S v` (`v` symmetric, `t = false`, or
  antisymmetric, `t = true`, in the sites of `S`); `symOp ρ t S`, the (anti)symmetrizer of the
  sites of `S`, which fixes such vectors (`symOp_apply_of_isSymOn`).
* `symSector ρ t a`, the abstract sector `ker N_{a+1}`: the vectors killed by every
  `(a + 1)`-site (anti)symmetrizer (`mem_symSector_iff`, `symSector_eq_top_of_le`).  It is
  invariant (`rep_mul_symOp`: `ρ σ Π_S = Π_{σ(S)} ρ σ`; **`symSector_le_comap`**).
* **Adjacent transpositions suffice** (`isSymOn_firstSites_of_adj`).
* **Restriction** to the first `n` of `n + 1` sites (`restrictRep`): `symOp_restrictRep`,
  `mem_symSector_restrictRep_iff`.
* For a unitary `ρ` (`hρ : IsUnitaryRep ρ`): the Gelfand–Tsetlin vectors of a tableau whose first
  `m` entries fill the first row (column) are (anti)symmetric in the first `m` sites
  (`isSymOn_firstSites_of_firstRow`, `isSymOn_firstSites_of_firstCol`); **a shape realised in an
  invariant subspace of the sector has first row (column) at most `a`**
  (`IsUnitaryRep.rowLen_le_of_isShape`, `IsUnitaryRep.colLen_le_of_isShape`); hence, in finite
  dimension, **the sectors lie in the shape spaces of the short shapes**
  (`IsUnitaryRep.symSector_le_iSup_shapeSpace_rowLen`, `…_colLen`, and the two-sided
  `IsUnitaryRep.symSector_inf_le_iSup_shapeSpace`).
* **The tensor sites** `(ℂ^V)^{⊗n}` (`LApp.SiteFamily.tensor (Fin n) V`, `siteRep V n`): the
  bridges `toEuclideanLin_tensor_symProjAt` and `tensor_sector_eq_symSector` (the sector `𝒢_a` of
  all sites is `symSector (siteRep V n) t a`), `tensor_sector_le_comap`, and
  **`tensor_sector_le_iSup_shapeSpace_rowLen`** (`ker N_{a+1}` contains only shapes with
  `α₁ ≤ a`), **`tensor_sector_le_iSup_shapeSpace_colLen`** (the column version),
  **`tensor_sector_inf_le_iSup_shapeSpace`** (both).  For the sites other than the last one
  (`univ.map Fin.castSuccEmb`, the form of `LApp.SiteFamily.comap_sector` along
  `Fin.castSuccEmb`): `tensor_sector_castSucc_eq_symSector_restrictRep`,
  `tensor_sector_castSucc_le_iSup_shapeSpace_rowLen`,
  `tensor_sector_castSucc_inf_le_iSup_shapeSpace` (shapes of `restrictRep (siteRep V (n + 1))`).

## Conventions

* `t : Bool` as in `LAppSymSectors`: `false` for symmetrizers (first rows), `true` for
  antisymmetrizers (first columns); the twist `LApp.SiteFamily.twist t τ` is `1`, resp. the sign.
  `symOp` is written like `LApp.SiteFamily.symProjAt_eq_sum`, with `ρ (Equiv.Perm.ofSubtype τ)` in
  place of `permAt S τ`.
* `symSector ρ t a` is the intersection of the kernels of the `(a + 1)`-site (anti)symmetrizers;
  that this is the kernel of their sum `N_{a+1}` (positivity,
  `LApp.SiteFamily.Nsym_mulVec_eq_zero_iff`) is needed only in the tensor bridges.  The bound `a`
  is the bound on the first row (column), as in `LApp.SiteFamily.sector`.
* Sums of shape spaces are written `⨆ (μ : YoungDiagram) (_ : P μ), shapeSpace ρ μ`, the form of
  `IsUnitaryRep.le_iSup_shapeSpace` (`PBTContentVectors2`) and of
  `IsUnitaryRep.mem_iSup_shapeSpace_iff`, `IsUnitaryRep.iSup_shapeSpace_inf`
  (`PBTShapeProjections`): `P μ := μ.rowLen 0 ≤ a`, `P μ := μ.colLen 0 ≤ a'`, or both.
* Edge cases: if `n ≤ a` the sector is everything and every realised shape has
  `μ.rowLen 0 ≤ μ.card = n ≤ a`; no hypothesis on `n`, `a` or `V` is needed.

## Consumers

* `PBTPortBound` (`contentBound : ContentBound`): each hole component of the one-hole space lies
  in the first-row sector of the remaining sites.  `tensor_sector_le_iSup_shapeSpace_rowLen` or
  `tensor_sector_castSucc_le_iSup_shapeSpace_rowLen` (for another model of the remaining sites:
  `IsUnitaryRep.symSector_le_iSup_shapeSpace_rowLen`, after identifying the sector with a
  `symSector`) puts it in the shapes with `α₁ ≤ a`.  Then `IsUnitaryRep.mem_iSup_shapeSpace_iff`
  gives `Π_α ψ = 0` for `α₁ > a`, and the contents of the boxes addable to the remaining shapes
  are at most `α₁ ≤ a` (`IsAddable.content_le_rowLen`, `PBTInduced`).
* `PBTTwoSided`: the two-sided forms `…_inf_le_iSup_shapeSpace`, with
  `IsAddable.neg_colLen_le_content` for the lower content bound.
-/

namespace Indefinite
namespace PBT

noncomputable section

/-! ### The first sites -/

/-- The first `m` sites `{0, …, m − 1}` of `Fin n` (all sites when `n ≤ m`). -/
def firstSites (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < m

@[simp] theorem mem_firstSites {n m : ℕ} {i : Fin n} : i ∈ firstSites n m ↔ (i : ℕ) < m := by
  simp [firstSites]

/-- There are `min n m` first sites (`Fin.card_filter_val_lt`). -/
theorem card_firstSites (n m : ℕ) : (firstSites n m).card = min n m :=
  Fin.card_filter_val_lt

theorem card_firstSites_of_le {n m : ℕ} (h : m ≤ n) : (firstSites n m).card = m := by
  rw [card_firstSites, min_eq_right h]

/-! ### Symmetric vectors, symmetrizers and sectors of a representation -/

section General

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Equiv.Perm (Fin n)) E)

/-- `v` is symmetric (`t = false`) or antisymmetric (`t = true`) in the sites of `S`: every
permutation `τ` of the sites of `S`, extended by the identity (`Equiv.Perm.ofSubtype τ`), acts on
`v` by its twist (`1`, resp. the sign of `τ`). -/
def IsSymOn (t : Bool) (S : Finset (Fin n)) (v : E) : Prop :=
  ∀ τ : Equiv.Perm S, ρ (Equiv.Perm.ofSubtype τ) v = LApp.SiteFamily.twist t τ • v

/-- The symmetrizer (`t = false`) or antisymmetrizer (`t = true`) of the sites of `S` in the
representation `ρ`: `(|S|!)⁻¹ Σ_τ twist t τ • ρ τ` over the permutations `τ` of the sites of `S`
(the paper's `Π^{sym}_S ⊗ I`).  On the tensor sites it is `LApp.SiteFamily.symProjAt t S`
(`toEuclideanLin_tensor_symProjAt`). -/
def symOp (t : Bool) (S : Finset (Fin n)) : Module.End ℂ E :=
  ((S.card.factorial : ℕ) : ℂ)⁻¹ •
    ∑ τ : Equiv.Perm S, LApp.SiteFamily.twist t τ • ρ (Equiv.Perm.ofSubtype τ)

/-- The sector `ker N_{a+1}` of `ρ`: the vectors killed by every `(a + 1)`-site symmetrizer
(`t = false`, "first row at most `a`") or antisymmetrizer (`t = true`, "first column at most
`a`").  On the tensor sites it is `LApp.SiteFamily.sector t a univ`
(`tensor_sector_eq_symSector`). -/
def symSector (t : Bool) (a : ℕ) : Submodule ℂ E :=
  ⨅ (S : Finset (Fin n)) (_ : S.card = a + 1), LinearMap.ker (symOp ρ t S)

variable {ρ}

theorem symOp_apply (t : Bool) (S : Finset (Fin n)) (v : E) :
    symOp ρ t S v = ((S.card.factorial : ℕ) : ℂ)⁻¹ •
      ∑ τ : Equiv.Perm S, LApp.SiteFamily.twist t τ • ρ (Equiv.Perm.ofSubtype τ) v := by
  simp only [symOp, LinearMap.smul_apply, LinearMap.sum_apply]

theorem mem_symSector_iff {t : Bool} {a : ℕ} {v : E} :
    v ∈ symSector ρ t a ↔ ∀ S : Finset (Fin n), S.card = a + 1 → symOp ρ t S v = 0 := by
  simp only [symSector, Submodule.mem_iInf, LinearMap.mem_ker]

/-- With at most `a` sites there is no `(a + 1)`-site (anti)symmetrizer: the sector is
everything. -/
theorem symSector_eq_top_of_le {t : Bool} {a : ℕ} (h : n ≤ a) : symSector ρ t a = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_symSector_iff]
  intro S hS
  have h1 := S.card_le_univ
  rw [Fintype.card_fin] at h1
  exact absurd hS (by omega)

/-- **The (anti)symmetrizer fixes the (anti)symmetric vectors.**

Proof route: `symOp_apply`; by `hv` each term is `twist t τ • twist t τ • v = v`
(`smul_smul`, `LApp.SiteFamily.twist_mul_self`, `one_smul`); there are `|S|!` terms
(`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_perm`, `Fintype.card_coe`), and
`(|S|!)⁻¹ • (|S|! • v) = v` (`Nat.cast_smul_eq_nsmul`, `smul_smul`, `inv_mul_cancel₀`,
`Nat.cast_ne_zero`, `Nat.factorial_ne_zero`). -/
theorem symOp_apply_of_isSymOn {t : Bool} {S : Finset (Fin n)} {v : E} (hv : IsSymOn ρ t S v) :
    symOp ρ t S v = v := by
  rw [symOp_apply]
  have hterm : ∀ τ : Equiv.Perm S,
      LApp.SiteFamily.twist t τ • ρ (Equiv.Perm.ofSubtype τ) v = v := fun τ => by
    rw [hv τ, smul_smul, LApp.SiteFamily.twist_mul_self, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

variable (ρ) in
/-- **Conjugation moves the (anti)symmetrized sites**: `ρ σ Π_S = Π_{σ(S)} ρ σ`.

Proof route: expand `symOp` (`Finset.smul_sum`, `Finset.mul_sum`, `Finset.sum_mul`,
`smul_mul_assoc`, `mul_smul_comm`, `← map_mul`).  Let `e : ↥S ≃ ↥(S.map σ.toEmbedding)` be
`σ.subtypeEquiv` (membership by `Finset.mem_map_equiv`).  For `τ : Equiv.Perm ↥S`,
`σ * ofSubtype τ = ofSubtype (e.permCongr τ) * σ` (evaluate at `x`, with `x ∈ S.map σ.toEmbedding`
or not: `Equiv.Perm.ofSubtype_apply_of_mem`, `Equiv.Perm.ofSubtype_apply_of_not_mem`) and
`twist t (e.permCongr τ) = twist t τ` (`Equiv.Perm.sign_permCongr`); reindex the sum by
`e.permCongr` (`Equiv.sum_comp`), and `(S.map σ.toEmbedding).card = S.card` (`Finset.card_map`). -/
theorem rep_mul_symOp (t : Bool) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ρ σ * symOp ρ t S = symOp ρ t (S.map σ.toEmbedding) * ρ σ := by
  let e : ↥S ≃ ↥(S.map σ.toEmbedding) :=
    { toFun := fun x => ⟨σ x, Finset.mem_map_of_mem σ.toEmbedding x.2⟩
      invFun := fun y => ⟨σ⁻¹ y, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        have h : σ⁻¹ y = x := by
          change σ.symm y = x
          rw [← hxy]
          exact σ.symm_apply_apply x
        rwa [h]⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y) }
  have hconj : ∀ τ : Equiv.Perm S,
      σ * Equiv.Perm.ofSubtype τ = Equiv.Perm.ofSubtype (e.permCongr τ) * σ := by
    intro τ
    ext x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ S
    · have hσx : σ x ∈ S.map σ.toEmbedding := Finset.mem_map_of_mem σ.toEmbedding hx
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ hx,
        Equiv.Perm.ofSubtype_apply_of_mem (e.permCongr τ) hσx]
      have hsymm : e.symm ⟨σ x, hσx⟩ = ⟨x, hx⟩ := e.symm_apply_apply ⟨x, hx⟩
      rw [Equiv.permCongr_apply, hsymm]
      rfl
    · have hσx : σ x ∉ S.map σ.toEmbedding := by
        intro hmem
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
        exact hx (σ.injective hyx ▸ hy)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hx,
        Equiv.Perm.ofSubtype_apply_of_not_mem (e.permCongr τ) hσx]
  have htwist : ∀ τ : Equiv.Perm S,
      LApp.SiteFamily.twist t (e.permCongr τ) = LApp.SiteFamily.twist t τ := by
    intro τ
    cases t <;> simp [LApp.SiteFamily.twist_false, LApp.SiteFamily.twist_true,
      Equiv.Perm.sign_permCongr]
  simp only [symOp, Finset.card_map, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv e.permCongr _ _ fun τ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← map_mul, hconj τ, map_mul, htwist τ]

variable (ρ) in
/-- **The sector is invariant** under every `ρ σ` (the hypothesis of
`Representation.subrepresentation`): the image of the sum of the `(a + 1)`-site symmetrizers
under conjugation is the same sum ("the sum is central").

Proof route: `mem_symSector_iff`, `Submodule.mem_comap`.  For `S` with `a + 1` sites put
`S' = S.map σ⁻¹.toEmbedding`.  It has `a + 1` sites again (`Finset.card_map`), and
`S'.map σ.toEmbedding = S` (`Finset.map_map`, `Equiv.Perm.mul_inv` / `Equiv.self_trans_symm`).
Then `rep_mul_symOp ρ t S' σ` gives `symOp ρ t S (ρ σ v) = ρ σ (symOp ρ t S' v) = ρ σ 0 = 0`. -/
theorem symSector_le_comap (t : Bool) (a : ℕ) (σ : Equiv.Perm (Fin n)) :
    symSector ρ t a ≤ (symSector ρ t a).comap (ρ σ) := by
  intro v hv
  rw [Submodule.mem_comap, mem_symSector_iff]
  rw [mem_symSector_iff] at hv
  intro S hS
  let S' : Finset (Fin n) := S.map σ⁻¹.toEmbedding
  have hS'card : S'.card = a + 1 := by
    rw [Finset.card_map, hS]
  have hS'map : S'.map σ.toEmbedding = S := by
    ext x
    simp only [S', Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change σ (σ.symm y) ∈ S
      rw [σ.apply_symm_apply]
      exact hy
    · intro hx
      exact ⟨σ⁻¹ x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
  have h := LinearMap.congr_fun (rep_mul_symOp ρ t S' σ) v
  simp only [Module.End.mul_apply, hS'map] at h
  rw [← h, hv S' hS'card, map_zero]

/-- **Adjacent transpositions suffice**: if every adjacent transposition `(a, a + 1)` of two of the
first `m` sites acts on `v` by its twist (fixes `v` for `t = false`, negates `v` for `t = true`),
then `v` is symmetric (antisymmetric) in the first `m` sites.

Proof route: first, every transposition `(x, y)` of two distinct first sites acts on `v` by its
twist, which is `if t then -1 else 1` (`LApp.SiteFamily.twist_true`, `twist_false`,
`Equiv.Perm.sign_swap`).  By `Equiv.swap_comm` assume `x < y` and induct on `y − x`.  The case
`y = x + 1` is `h`.  For `x + 1 < y` put `z = x + 1`; then `swap x y = swap z x * swap y z * swap z x`
(`Equiv.swap_mul_swap_mul_swap`), so `map_mul` and the induction hypothesis give three factors
acting by the same `±1`, whose square is `1`.  Second, induct on `τ : Equiv.Perm ↥(firstSites n m)`
with `Equiv.Perm.swap_induction_on`: `map_one`, `SiteFamily.twist_one`; and
`Equiv.Perm.ofSubtype_swap_eq`, `map_mul`, `LApp.SiteFamily.twist_mul`, `Equiv.Perm.sign_swap` for
a transposition of the subtype (its two entries are distinct first sites, `mem_firstSites`). -/
theorem isSymOn_firstSites_of_adj {t : Bool} {m : ℕ} {v : E}
    (h : ∀ a b : Fin n, (b : ℕ) = (a : ℕ) + 1 → (b : ℕ) < m →
      ρ (Equiv.swap a b) v = LApp.SiteFamily.twist t (Equiv.swap a b) • v) :
    IsSymOn ρ t (firstSites n m) v := by
  have htwist_swap : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {x y : κ}, x ≠ y →
      LApp.SiteFamily.twist t (Equiv.swap x y) = if t then (-1 : ℂ) else 1 := by
    intro κ _ _ x y hxy
    cases t
    · rfl
    · simp [LApp.SiteFamily.twist_true, Equiv.Perm.sign_swap hxy]
  have hlt : ∀ d : ℕ, ∀ x y : Fin n, (y : ℕ) = (x : ℕ) + d + 1 → (y : ℕ) < m →
      ρ (Equiv.swap x y) v = (if t then (-1 : ℂ) else 1) • v := by
    intro d
    induction d with
    | zero =>
      intro x y hxy hym
      have hne : x ≠ y := Fin.ne_of_val_ne (by omega)
      rw [h x y (by omega) hym, htwist_swap hne]
    | succ d ih =>
      intro x y hxy hym
      let z : Fin n := ⟨(x : ℕ) + 1, by have := y.isLt; omega⟩
      have hxz : x ≠ z := Fin.ne_of_val_ne (by simp [z])
      have hzy : z ≠ y := Fin.ne_of_val_ne (by simp [z]; omega)
      have hxy_ne : x ≠ y := Fin.ne_of_val_ne (by omega)
      have hswap : Equiv.swap x y = Equiv.swap x z * Equiv.swap z y * Equiv.swap x z := by
        ext w
        simp only [Equiv.Perm.mul_apply]
        by_cases hwx : w = x
        · subst hwx
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hxy_ne.symm hzy.symm]
        · by_cases hwy : w = y
          · subst hwy
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy_ne.symm hzy.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hwz : w = z
            · subst hwz
              rw [Equiv.swap_apply_of_ne_of_ne hxz.symm hzy, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hxz hxy_ne, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_of_ne_of_ne hwx hwz,
                Equiv.swap_apply_of_ne_of_ne hwz hwy, Equiv.swap_apply_of_ne_of_ne hwx hwz]
      have h1 : ρ (Equiv.swap x z) v = (if t then (-1 : ℂ) else 1) • v := by
        rw [h x z (by simp [z]) (by simp [z]; omega), htwist_swap hxz]
      have h2 : ρ (Equiv.swap z y) v = (if t then (-1 : ℂ) else 1) • v :=
        ih z y (by simp [z]; omega) hym
      rw [hswap, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        h1, map_smul, h2, map_smul, map_smul, h1, smul_smul, smul_smul]
      congr 1
      cases t <;> simp [mul_neg]
  have hswap_any : ∀ x y : Fin n, x ∈ firstSites n m → y ∈ firstSites n m → x ≠ y →
      ρ (Equiv.swap x y) v = (if t then (-1 : ℂ) else 1) • v := by
    intro x y hx hy hne
    rw [mem_firstSites] at hx hy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
    · exact hlt ((y : ℕ) - (x : ℕ) - 1) x y (by omega) hy
    · rw [Equiv.swap_comm]
      exact hlt ((x : ℕ) - (y : ℕ) - 1) y x (by omega) hx
  intro τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one, map_one, Module.End.one_apply, LApp.SiteFamily.twist_one, one_smul]
  | swap_mul f x y hxy ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, map_smul,
      Equiv.Perm.ofSubtype_swap_eq, hswap_any x.1 y.1 x.2 y.2 (fun h' => hxy (Subtype.ext h')),
      LApp.SiteFamily.twist_mul, htwist_swap hxy, smul_smul, mul_comm]

end General

/-! ### Restriction to the sites other than the last one -/

section Restrict

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) E)

/-- **Restriction**: the (anti)symmetrizer of the sites `S` in the restriction `restrictRep ρ`
(`S_n` on the first `n` of `n + 1` sites, embedded by `castPerm`) is the (anti)symmetrizer of the
sites `S.map Fin.castSuccEmb` in `ρ`.

Proof route: as for `rep_mul_symOp`, with `e : ↥S ≃ ↥(S.map Fin.castSuccEmb)`,
`x ↦ ⟨(x : Fin n).castSucc, Finset.mem_map_of_mem _ x.2⟩`.  Then
`castPerm (ofSubtype τ) = ofSubtype (e.permCongr τ)` (evaluate by `Fin.lastCases`:
`castPerm_last`, `castPerm_castSucc`, `Equiv.Perm.ofSubtype_apply_of_mem`,
`Equiv.Perm.ofSubtype_apply_of_not_mem`); conclude with `Equiv.Perm.sign_permCongr`,
`Equiv.sum_comp` and `Finset.card_map`. -/
theorem symOp_restrictRep (t : Bool) (S : Finset (Fin n)) :
    symOp (restrictRep ρ) t S = symOp ρ t (S.map Fin.castSuccEmb) := by
  have hne : ∀ y : ↥(S.map Fin.castSuccEmb), y.1 ≠ Fin.last n := fun y => by
    obtain ⟨x, _, hxy⟩ := Finset.mem_map.mp y.2
    rw [← hxy]
    exact Fin.castSucc_ne_last x
  let e : ↥S ≃ ↥(S.map Fin.castSuccEmb) :=
    { toFun := fun x => ⟨(x : Fin n).castSucc, Finset.mem_map_of_mem Fin.castSuccEmb x.2⟩
      invFun := fun y =>
        ⟨y.1.castPred (hne y), by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
          have h : y.1.castPred (hne y) = x := by
            apply Fin.castSucc_injective n
            rw [Fin.castSucc_castPred]
            exact hxy.symm
          rwa [h]⟩
      left_inv := fun x => Subtype.ext (by
        apply Fin.castSucc_injective n
        dsimp only
        exact Fin.castSucc_castPred _ _)
      right_inv := fun y => Subtype.ext (by
        dsimp only
        exact Fin.castSucc_castPred _ _) }
  have hcast : ∀ τ : Equiv.Perm S,
      castPerm (Equiv.Perm.ofSubtype τ) = Equiv.Perm.ofSubtype (e.permCongr τ) := by
    intro τ
    ext x
    cases x using Fin.lastCases with
    | last =>
      have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
        intro hmem
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
        exact Fin.castSucc_ne_last y hy
      rw [castPerm_last, Equiv.Perm.ofSubtype_apply_of_not_mem _ hnot]
    | cast i =>
      rw [castPerm_castSucc]
      by_cases hi : i ∈ S
      · have hi' : i.castSucc ∈ S.map Fin.castSuccEmb :=
          Finset.mem_map_of_mem Fin.castSuccEmb hi
        rw [Equiv.Perm.ofSubtype_apply_of_mem τ hi,
          Equiv.Perm.ofSubtype_apply_of_mem (e.permCongr τ) hi']
        have hsymm : e.symm ⟨i.castSucc, hi'⟩ = ⟨i, hi⟩ := e.symm_apply_apply ⟨i, hi⟩
        rw [Equiv.permCongr_apply, hsymm]
        rfl
      · have hi' : i.castSucc ∉ S.map Fin.castSuccEmb := by
          intro hmem
          obtain ⟨y, hy, hyi⟩ := Finset.mem_map.mp hmem
          exact hi (Fin.castSucc_injective n hyi ▸ hy)
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hi,
          Equiv.Perm.ofSubtype_apply_of_not_mem (e.permCongr τ) hi']
  have htwist : ∀ τ : Equiv.Perm S,
      LApp.SiteFamily.twist t (e.permCongr τ) = LApp.SiteFamily.twist t τ := by
    intro τ
    cases t <;> simp [LApp.SiteFamily.twist_false, LApp.SiteFamily.twist_true,
      Equiv.Perm.sign_permCongr]
  simp only [symOp, restrictRep_apply, Finset.card_map]
  congr 1
  refine Fintype.sum_equiv e.permCongr _ _ fun τ => ?_
  rw [hcast τ, htwist τ]

variable {ρ} in
/-- The sector of the restriction: the vectors killed by the `(a + 1)`-site (anti)symmetrizers of
`ρ` on sites other than the last one. -/
theorem mem_symSector_restrictRep_iff {t : Bool} {a : ℕ} {v : E} :
    v ∈ symSector (restrictRep ρ) t a ↔
      ∀ S : Finset (Fin n), S.card = a + 1 → symOp ρ t (S.map Fin.castSuccEmb) v = 0 := by
  simp only [mem_symSector_iff, symOp_restrictRep]

end Restrict

/-! ### Unitary representations: realised shapes of the sectors -/

section Unitary

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (Equiv.Perm (Fin n)) E}

namespace IsUnitaryRep

/-- **First row**: the Gelfand–Tsetlin vectors of a tableau whose first `m` entries fill the first
row are symmetric in the first `m` sites (the cell of `a + 1` lies directly right of the cell of
`a`, `swap_apply_of_cell_right`, and `isSymOn_firstSites_of_adj`). -/
theorem isSymOn_firstSites_of_firstRow (hρ : IsUnitaryRep ρ) {T : StdTableau n} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {m : ℕ}
    (hT : ∀ i : Fin n, (i : ℕ) < m → T.cell i = (0, (i : ℕ))) :
    IsSymOn ρ false (firstSites n m) v :=
  isSymOn_firstSites_of_adj fun a b hab hbm => by
    rw [LApp.SiteFamily.twist_false, one_smul]
    exact hρ.swap_apply_of_cell_right hv hab (by rw [hT b hbm, hT a (by omega), hab])

/-- **First column**: the Gelfand–Tsetlin vectors of a tableau whose first `m` entries fill the
first column are antisymmetric in the first `m` sites (the cell of `a + 1` lies directly below the
cell of `a`, `swap_apply_of_cell_below`, and `isSymOn_firstSites_of_adj`). -/
theorem isSymOn_firstSites_of_firstCol (hρ : IsUnitaryRep ρ) {T : StdTableau n} {v : E}
    (hv : v ∈ weightSpace ρ T.weight) {m : ℕ}
    (hT : ∀ i : Fin n, (i : ℕ) < m → T.cell i = ((i : ℕ), 0)) :
    IsSymOn ρ true (firstSites n m) v :=
  isSymOn_firstSites_of_adj fun a b hab hbm => by
    rw [LApp.SiteFamily.twist_true, Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by omega)),
      hρ.swap_apply_of_cell_below hv hab (by rw [hT b hbm, hT a (by omega), hab])]
    simp

/-- **A shape realised in the first-row sector has first row at most `a`**: if the invariant
subspace `W` lies in `ker N_{a+1}` (`symSector ρ false a`), every shape realised in `W` (a
realised shape of the restriction `Representation.subrepresentation ρ W hW`) has `μ.rowLen 0 ≤ a`.

Proof route: by contradiction, `a + 1 ≤ μ.rowLen 0`.  Then `μ.card = n` (`IsShape.card_eq`), so
`a + 1 ≤ n` (`rowLen_le_card`); `subst` the equation `μ.card = n`.  `StdTableau.exists_firstRow μ`
gives a tableau `T` of shape `μ` whose first `a + 1` entries fill the first row.  `T` labels a
weight of the restriction (`(hρ.subrepresentation hW).isWeight_of_isShape hμ`), so
`W ⊓ weightSpace ρ T.weight ≠ ⊥` (`isWeight_subrepresentation_iff`); pick `w ≠ 0` in it
(`Submodule.ne_bot_iff`).  By `isSymOn_firstSites_of_firstRow`, `w` is symmetric in
`firstSites n (a + 1)`, a set of `a + 1` sites (`card_firstSites_of_le`).  Hence
`w = symOp ρ false (firstSites n (a + 1)) w = 0` (`symOp_apply_of_isSymOn`, `hWa`,
`mem_symSector_iff`), a contradiction. -/
theorem rowLen_le_of_isShape (hρ : IsUnitaryRep ρ) {W : Submodule ℂ E}
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) {a : ℕ} (hWa : W ≤ symSector ρ false a) {μ : YoungDiagram}
    (hμ : IsShape (Representation.subrepresentation ρ W hW) μ) : μ.rowLen 0 ≤ a := by
  by_contra hlt
  have ha : a + 1 ≤ μ.rowLen 0 := by omega
  have hcard : μ.card = n := hμ.card_eq
  subst hcard
  have hle : a + 1 ≤ μ.card := ha.trans (rowLen_le_card μ)
  obtain ⟨T, hTshape, hTcell⟩ := StdTableau.exists_firstRow μ ha
  have hTw : IsWeight (Representation.subrepresentation ρ W hW) T.weight :=
    (hρ.subrepresentation hW).isWeight_of_isShape hμ hTshape
  obtain ⟨w, ⟨hwW, hwT⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp
    ((isWeight_subrepresentation_iff hW).mp hTw)
  have hsym : IsSymOn ρ false (firstSites μ.card (a + 1)) w :=
    hρ.isSymOn_firstSites_of_firstRow hwT hTcell
  have hfix : symOp ρ false (firstSites μ.card (a + 1)) w = w :=
    symOp_apply_of_isSymOn hsym
  have hzero : symOp ρ false (firstSites μ.card (a + 1)) w = 0 :=
    mem_symSector_iff.mp (hWa hwW) _ (card_firstSites_of_le hle)
  exact hw0 (hfix.symm.trans hzero)

/-- **A shape realised in the first-column sector has first column at most `a`** (antisymmetrizers):
the column version of `rowLen_le_of_isShape`, with `colLen_le_card`,
`StdTableau.exists_firstCol` and `isSymOn_firstSites_of_firstCol`. -/
theorem colLen_le_of_isShape (hρ : IsUnitaryRep ρ) {W : Submodule ℂ E}
    (hW : ∀ σ, W ≤ W.comap (ρ σ)) {a : ℕ} (hWa : W ≤ symSector ρ true a) {μ : YoungDiagram}
    (hμ : IsShape (Representation.subrepresentation ρ W hW) μ) : μ.colLen 0 ≤ a := by
  by_contra hlt
  have ha : a + 1 ≤ μ.colLen 0 := by omega
  have hcard : μ.card = n := hμ.card_eq
  subst hcard
  have hle : a + 1 ≤ μ.card := ha.trans (colLen_le_card μ)
  obtain ⟨T, hTshape, hTcell⟩ := StdTableau.exists_firstCol μ ha
  have hTw : IsWeight (Representation.subrepresentation ρ W hW) T.weight :=
    (hρ.subrepresentation hW).isWeight_of_isShape hμ hTshape
  obtain ⟨w, ⟨hwW, hwT⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp
    ((isWeight_subrepresentation_iff hW).mp hTw)
  have hsym : IsSymOn ρ true (firstSites μ.card (a + 1)) w :=
    hρ.isSymOn_firstSites_of_firstCol hwT hTcell
  have hfix : symOp ρ true (firstSites μ.card (a + 1)) w = w :=
    symOp_apply_of_isSymOn hsym
  have hzero : symOp ρ true (firstSites μ.card (a + 1)) w = 0 :=
    mem_symSector_iff.mp (hWa hwW) _ (card_firstSites_of_le hle)
  exact hw0 (hfix.symm.trans hzero)

/-- **`ker N_{a+1}` contains only shapes with `α₁ ≤ a`**: the first-row sector lies in the sum of
the shape spaces of the shapes with first row at most `a` (`le_iSup_shapeSpace`,
`rowLen_le_of_isShape`). -/
theorem symSector_le_iSup_shapeSpace_rowLen [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (a : ℕ) :
    symSector ρ false a ≤ ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a), shapeSpace ρ μ :=
  hρ.le_iSup_shapeSpace (symSector_le_comap ρ false a) fun _ hμ =>
    hρ.rowLen_le_of_isShape (symSector_le_comap ρ false a) le_rfl hμ

/-- **The column version**: the first-column sector (antisymmetrizers) lies in the sum of the
shape spaces of the shapes with first column at most `a`. -/
theorem symSector_le_iSup_shapeSpace_colLen [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (a : ℕ) :
    symSector ρ true a ≤ ⨆ (μ : YoungDiagram) (_ : μ.colLen 0 ≤ a), shapeSpace ρ μ :=
  hρ.le_iSup_shapeSpace (symSector_le_comap ρ true a) fun _ hμ =>
    hρ.colLen_le_of_isShape (symSector_le_comap ρ true a) le_rfl hμ

/-- **Two-sided sectors**: the vectors with first row at most `a` and first column at most `a'`
lie in the sum of the shape spaces of the shapes with `α₁ ≤ a` and `ℓ(α) ≤ a'`. -/
theorem symSector_inf_le_iSup_shapeSpace [FiniteDimensional ℂ E] (hρ : IsUnitaryRep ρ)
    (a a' : ℕ) :
    symSector ρ false a ⊓ symSector ρ true a' ≤
      ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a ∧ μ.colLen 0 ≤ a'), shapeSpace ρ μ := by
  have hW : ∀ σ, symSector ρ false a ⊓ symSector ρ true a' ≤
      (symSector ρ false a ⊓ symSector ρ true a').comap (ρ σ) := fun σ => by
    rw [Submodule.comap_inf]
    exact inf_le_inf (symSector_le_comap ρ false a σ) (symSector_le_comap ρ true a' σ)
  exact hρ.le_iSup_shapeSpace hW fun _ hμ =>
    ⟨hρ.rowLen_le_of_isShape hW inf_le_left hμ, hρ.colLen_le_of_isShape hW inf_le_right hμ⟩

end IsUnitaryRep

end Unitary

/-! ### The tensor sites `(ℂ^V)^{⊗n}` -/

section Tensor

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bridge**: on the tensor sites `(ℂ^V)^{⊗n}`, the (anti)symmetrizer `symProjAt t S` of
`LAppSymSectors` is the (anti)symmetrizer `symOp` of the site-permutation representation
`siteRep V n`.

Proof route: `LApp.SiteFamily.tensor_symProjAt`, `symOp`, `map_smul`, `map_sum`
(`Matrix.toEuclideanLin` is a linear equivalence); termwise
`LApp.SiteFamily.wordMat (Equiv.Perm.ofSubtype τ) = siteMatrix V n (Equiv.Perm.ofSubtype τ)` by
`rfl` (both are the permutation matrix of `x ↦ x ∘ σ`), and `toEuclideanLin_siteMatrix`. -/
theorem toEuclideanLin_tensor_symProjAt (t : Bool) (S : Finset (Fin n)) :
    Matrix.toEuclideanLin ((LApp.SiteFamily.tensor (Fin n) V).symProjAt t S) =
      symOp (siteRep V n) t S := by
  rw [LApp.SiteFamily.tensor_symProjAt, symOp, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul]
  congr 1
  exact toEuclideanLin_siteMatrix V n (Equiv.Perm.ofSubtype τ)

/-- **Bridge**: on the tensor sites, the sector `𝒢_a = ker N_{a+1}` of all sites
(`LApp.SiteFamily.sector`) is the abstract sector `symSector (siteRep V n) t a`.

Proof route: `ext ψ`; `LApp.SiteFamily.mem_sector_iff_forall` and `mem_symSector_iff` (every `T`
is a subset of `univ`, `Finset.subset_univ`); by `toEuclideanLin_tensor_symProjAt`,
`symOp (siteRep V n) t T ψ = WithLp.toLp 2 (symProjAt t T *ᵥ WithLp.ofLp ψ)`
(`Matrix.toEuclideanLin_apply`), which vanishes iff `symProjAt t T *ᵥ WithLp.ofLp ψ = 0`
(`WithLp.toLp_eq_zero`). -/
theorem tensor_sector_eq_symSector (t : Bool) (a : ℕ) :
    (LApp.SiteFamily.tensor (Fin n) V).sector t a Finset.univ = symSector (siteRep V n) t a := by
  ext ψ
  rw [LApp.SiteFamily.mem_sector_iff_forall, mem_symSector_iff]
  constructor
  · intro h S hS
    rw [← toEuclideanLin_tensor_symProjAt, Matrix.toLpLin_apply, WithLp.toLp_eq_zero]
    exact h S (Finset.subset_univ S) hS
  · intro h S _ hS
    have h0 := h S hS
    rwa [← toEuclideanLin_tensor_symProjAt, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] at h0

/-- The sectors of the tensor sites are invariant under the site permutations. -/
theorem tensor_sector_le_comap (t : Bool) (a : ℕ) (σ : Equiv.Perm (Fin n)) :
    (LApp.SiteFamily.tensor (Fin n) V).sector t a Finset.univ ≤
      ((LApp.SiteFamily.tensor (Fin n) V).sector t a Finset.univ).comap (siteRep V n σ) := by
  rw [tensor_sector_eq_symSector]
  exact symSector_le_comap (siteRep V n) t a σ

/-- **`ker N_{a+1}` contains only shapes with `α₁ ≤ a`** (tensor sites): the sector of first row
at most `a` of `(ℂ^V)^{⊗n}` lies in the sum of the shape spaces of `siteRep V n` of the shapes
with `α₁ ≤ a`. -/
theorem tensor_sector_le_iSup_shapeSpace_rowLen (a : ℕ) :
    (LApp.SiteFamily.tensor (Fin n) V).sector false a Finset.univ ≤
      ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a), shapeSpace (siteRep V n) μ := by
  rw [tensor_sector_eq_symSector]
  exact (siteRep_isUnitary V n).symSector_le_iSup_shapeSpace_rowLen a

/-- **The column version** (tensor sites, antisymmetrizers): the sector of first column at most
`a` lies in the sum of the shape spaces of the shapes with `ℓ(α) ≤ a`. -/
theorem tensor_sector_le_iSup_shapeSpace_colLen (a : ℕ) :
    (LApp.SiteFamily.tensor (Fin n) V).sector true a Finset.univ ≤
      ⨆ (μ : YoungDiagram) (_ : μ.colLen 0 ≤ a), shapeSpace (siteRep V n) μ := by
  rw [tensor_sector_eq_symSector]
  exact (siteRep_isUnitary V n).symSector_le_iSup_shapeSpace_colLen a

/-- **Two-sided sectors** (tensor sites): first row at most `a` and first column at most `a'`. -/
theorem tensor_sector_inf_le_iSup_shapeSpace (a a' : ℕ) :
    (LApp.SiteFamily.tensor (Fin n) V).sector false a Finset.univ ⊓
        (LApp.SiteFamily.tensor (Fin n) V).sector true a' Finset.univ ≤
      ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a ∧ μ.colLen 0 ≤ a'),
        shapeSpace (siteRep V n) μ := by
  rw [tensor_sector_eq_symSector, tensor_sector_eq_symSector]
  exact (siteRep_isUnitary V n).symSector_inf_le_iSup_shapeSpace a a'

/-- **Bridge for the sites other than the last one**: on `(ℂ^V)^{⊗(n+1)}`, the sector `𝒢_a` of
the first `n` sites (`univ.map Fin.castSuccEmb`: all sites but `Fin.last n`) is the sector of
the restriction `restrictRep (siteRep V (n + 1))` of the site permutations to `S_n`.

Proof route: `ext ψ`; `LApp.SiteFamily.mem_sector_iff_forall` and
`mem_symSector_restrictRep_iff`.  The subsets `T ⊆ univ.map Fin.castSuccEmb` with `a + 1`
elements are the `S.map Fin.castSuccEmb` with `S.card = a + 1` (`Finset.subset_map_iff`,
`Finset.card_map`); conclude as in `tensor_sector_eq_symSector`, with
`toEuclideanLin_tensor_symProjAt`. -/
theorem tensor_sector_castSucc_eq_symSector_restrictRep (t : Bool) (a : ℕ) :
    (LApp.SiteFamily.tensor (Fin (n + 1)) V).sector t a (Finset.univ.map Fin.castSuccEmb) =
      symSector (restrictRep (siteRep V (n + 1))) t a := by
  ext ψ
  rw [LApp.SiteFamily.mem_sector_iff_forall, mem_symSector_restrictRep_iff]
  constructor
  · intro h S hS
    rw [← toEuclideanLin_tensor_symProjAt, Matrix.toLpLin_apply, WithLp.toLp_eq_zero]
    exact h (S.map Fin.castSuccEmb)
      (Finset.subset_map_iff.mpr ⟨S, Finset.subset_univ S, rfl⟩)
      (by rw [Finset.card_map, hS])
  · intro h T hTsub hTcard
    obtain ⟨S, -, rfl⟩ := Finset.subset_map_iff.mp hTsub
    have h0 := h S (by rwa [Finset.card_map] at hTcard)
    rwa [← toEuclideanLin_tensor_symProjAt, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] at h0

/-- **`ker N_{a+1}` of the sites other than the last one** contains only shapes of `S_n` with
`α₁ ≤ a` (`IsUnitaryRep.restrict`). -/
theorem tensor_sector_castSucc_le_iSup_shapeSpace_rowLen (a : ℕ) :
    (LApp.SiteFamily.tensor (Fin (n + 1)) V).sector false a (Finset.univ.map Fin.castSuccEmb) ≤
      ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a),
        shapeSpace (restrictRep (siteRep V (n + 1))) μ := by
  rw [tensor_sector_castSucc_eq_symSector_restrictRep]
  exact (siteRep_isUnitary V (n + 1)).restrict.symSector_le_iSup_shapeSpace_rowLen a

/-- **Two-sided sectors of the sites other than the last one**: first row at most `a` and first
column at most `a'`. -/
theorem tensor_sector_castSucc_inf_le_iSup_shapeSpace (a a' : ℕ) :
    (LApp.SiteFamily.tensor (Fin (n + 1)) V).sector false a (Finset.univ.map Fin.castSuccEmb) ⊓
        (LApp.SiteFamily.tensor (Fin (n + 1)) V).sector true a'
          (Finset.univ.map Fin.castSuccEmb) ≤
      ⨆ (μ : YoungDiagram) (_ : μ.rowLen 0 ≤ a ∧ μ.colLen 0 ≤ a'),
        shapeSpace (restrictRep (siteRep V (n + 1))) μ := by
  rw [tensor_sector_castSucc_eq_symSector_restrictRep,
    tensor_sector_castSucc_eq_symSector_restrictRep]
  exact (siteRep_isUnitary V (n + 1)).restrict.symSector_inf_le_iSup_shapeSpace a a'

end Tensor

end

end PBT
end Indefinite
