import Indefinite.LAppPortBound

/-!
# One leg of a Bell insertion, part A: center operators and site-wise powers (`LAppLegA`)

First part of the Tier C module `LAppLeg` (row `LAppLeg` of Tier C outline, Part 5.6,
claim `[L15]`), split off for length. Consumers import `Indefinite.LAppLeg`, which imports this
file. Both files import the Tier C module `LAppPortBound` (the one-hole model `HoleIdx`, `FullIdx`,
`insertV`, `insertVE`, the sectors `holeSectorE` and the `Prop` `PortBoundAt`) and no other Tier C
module.

**Paper.** Appendix D (`weights.tex`), subsection `app:symbols`, inequality `eq:leg`: for `V`
inserting the two Bell pairs with center `(R, I_s)` at the partners `(I_t, O_t)` ("the row of
Appendix C in dimension `N`") and any positive `X` on one center leg, on remaining-site sectors of
first row at most `a`, `V† X V ⪯ (av X + a ‖X‖/N) I`. The proof there: for a projection of rank
`r`, "split the partners according to membership in its conjugate subspace on that leg"; the
insertion then has norm `√(r/n)`, the remaining members keep first row at most `a`, and
`eq:portbound` in dimension `rn` gives `(r/n)(1 + a/(rn)) = r/n + a/N`; "integrate the spectral
projections of `X`".

**Plan.** lower-bound appendix outline: claim `[L15]` (Part 1.B) and its proof steps (1)–(5)
(Part 2.B: layer cake, Bell transfer of the projection, sectors kept, `[L6]` in dimension `rn`,
`[L6]` for a subspace of each site), §5.1 entry `LAppLeg`. Tier C outline: Part 5.6 (row
`LAppLeg`). `LAppPortBound`, section "Use by the consumers" (the pattern blocks as field maps).

## Content of this part

* `centerOp ι V E X F = (X ⊗ 1_{partners}) ⊗ F` on `FullIdx ι V × E`: `X` on the center letter,
  `F` on the spectator, the identity on the partners; its algebra `centerOp_one`,
  `centerOp_add_left`, `centerOp_smul_left`, `centerOp_mul`, `centerOp_conjTranspose`.
  `letterProj S`: the projection onto the letters of `S` (a coordinate subspace of a site).
* Site-wise Kronecker powers: `kronPow κ V W = W^{⊗κ}` on the words `κ → V` (multiplicative,
  `*`-preserving, unitary for unitary `W`, commuting with the word permutations `wordMat σ`), and
  `holeKronPow ι V W = ⊕_i W^{⊗(ι ∖ {i})}` on the one-hole space (the same algebra).
* Sectors under site-wise and spectator maps: `holeKronPow_commute_symProjAt`,
  `holeKronPow_kronecker_mapsTo` (a site-wise power keeps the sectors), and
  `one_kronecker_mapsTo_holeSectorE` (a map `G : E → E'` of the spectator keeps them);
  `insertVE_mul_one_kronecker` (the insertion commutes with spectator maps).
* Covariance of the insertion: `insertV_mul_holeKronPow` (`V W^{⊗} = (W̄ ⊗ W^{⊗}) V` for unitary
  `W`, from `(W̄ ⊗ W)|Φ⟩ = |Φ⟩`) and `holeKronPow_conj_gram`: conjugating `V† (X_c ⊗ F) V` by the
  site-wise power of `Ū` replaces `X` by `U† X U`. Hence a positive `X` may be diagonalised.
* The finite layer cake `LAppLegAAux.sum_mul_le_of_subset_sum_le`: if all subset sums of `μ`
  satisfy `∑_S μ ≤ (|S| + a) m`, then `∑ d μ ≤ (∑ d + a c) m` for `0 ≤ d ≤ c`.

## Conventions

* As in `LAppPortBound`: sites `ι`, letters `V` (`h = |V|`), spectator `E` (other registers); the
  one-hole space is indexed by `HoleIdx ι V × E`, the full list by `FullIdx ι V × E`
  (`FullIdx ι V = V × (ι → V)`: center letter, then the partner letters); matrices act on
  `EuclideanSpace ℂ _` by `Matrix.toEuclideanLin`.
* `W.map star` is the entrywise conjugate `W̄` (so `(W.map star)ᵀ = Wᴴ`).
* `kronPow κ V W` for `κ` empty is the `1 × 1` identity; `kronPow κ V W = piKron fun _ => W` of
  `LAppExceptionalA` (not imported here).
* `holeKronPow ι V W` is block diagonal over the hole (`Matrix.blockDiagonal'`); next to a
  spectator it is used as `holeKronPow ι V W ⊗ₖ 1`.
* Nothing in this part needs `[Nonempty V]` or the port bound.

## Proof routes

* `kronPow_mul`: entrywise (`Matrix.mul_apply`); `∑_z ∏_j W (x j) (z j) * W' (z j) (y j) =
  ∏_j ∑_v W (x j) v * W' v (y j)` (`Finset.prod_mul_distrib`, `Finset.prod_univ_sum` with
  `Fintype.piFinset_univ`). `kronPow_one`: `Matrix.one_apply`, `Finset.prod_boole` and
  `funext_iff`. `kronPow_conjTranspose`: `Matrix.conjTranspose_apply`, `star_prod`.
* `kronPow_commute_wordMat`: entrywise with `SiteFamily.wordMat_apply` (`[x ∘ σ = y]`); both
  products equal `∏_j W (x (σ j)) (y j)` after reindexing by `σ` (`Equiv.prod_comp`), the sums
  collapsing by `Finset.sum_ite_eq`.
* `holeKronPow_*` algebra: `Matrix.blockDiagonal'_mul` (stated right to left),
  `Matrix.blockDiagonal'_one`, `Matrix.blockDiagonal'_conjTranspose` and the `kronPow` lemmas.
* `holeKronPow_commute_symProjAt`: by slices. The summand embedding `y ↦ ⟨i, y⟩` is a field map
  (`SiteFamily.IsFieldMap`, `w = id`) from `SiteFamily.tensor {j // j ≠ i} V` to
  `(holeSites ι V).comap (Function.Embedding.subtype _)`, so `IsFieldMap.symProjAt_mul`,
  `comap_symProjAt` and `tensor_symProjAt` show: for `i ∉ T` the symmetrizer `Π_T` acts on the
  summand `i` as `(|T|!)⁻¹ ∑_σ twist • wordMat (ofSubtype σ)`, which commutes with
  `kronPow {j // j ≠ i} V W` (`kronPow_commute_wordMat`); for `i ∈ T` both products vanish on that
  summand (site `i` is absent: `TC.Lens.op_mul_apply_of_get_eq_none`,
  `TC.Lens.mul_op_apply_of_get_eq_none`). `holeKronPow` is block diagonal over the hole
  (`Matrix.blockDiagonal'_apply`). Alternatively compare entries with `TC.Lens.op_apply`.
* `holeKronPow_kronecker_mapsTo`, `one_kronecker_mapsTo_holeSectorE`: `mem_sector_iff_forall`,
  `holeSitesE_symProjAt` (`Π_T ⊗ 1`) and `Matrix.mul_kronecker_mul`:
  `(Π_T ⊗ 1)(𝒲 ⊗ 1) = (𝒲 ⊗ 1)(Π_T ⊗ 1)` resp. `(Π_T ⊗ 1)(1 ⊗ G) = (1 ⊗ G)(Π_T ⊗ 1)`; then
  `Matrix.mulVec_mulVec`.
* `insertV_mul_holeKronPow`: entrywise (`insertV_apply`). The left entry at `((x₀, x), ⟨i, y⟩)`
  is `h^{-1/2} [x₀ = x i] ∏_{j ≠ i} W (x j) (y j)`. On the right only `x'` equal to `y` off `i`
  contribute, with `x₀' = x' i` free: `∑_{x₀'} conj (W x₀ x₀') W (x i) x₀' = (W Wᴴ) (x i) x₀ =
  [x i = x₀]` (`Matrix.mem_unitaryGroup_iff`), and the product over `ι` splits at `i`
  (`Fintype.prod_eq_mul_prod_compl`, the subtype `{j // j ≠ i}`).
* `holeKronPow_conj_gram`: with `W = U.map star` (unitary; `(U.map star).map star = U` by
  `Matrix.map_map` and `star_star`), `insertVE * (𝒲 ⊗ 1) = ((U ⊗ₖ R) ⊗ₖ 1) * insertVE` with
  `R = kronPow ι V W` (from `insertV_mul_holeKronPow`, `Matrix.mul_kronecker_mul`); then
  `Matrix.conjTranspose_mul`, `Matrix.conjTranspose_kronecker`, `Matrix.mul_kronecker_mul` and
  `Rᴴ R = 1` (`kronPow_mem_unitaryGroup`, `Matrix.mem_unitaryGroup_iff'`).
* `sum_mul_le_of_subset_sum_le`: strong induction on `s` (`Finset.strongInduction`). For `s`
  nonempty take a minimiser `v₀` of `d` (`Finset.exists_min_image`), `d₀ = d v₀ ∈ [0, c]`:
  `∑_s d μ = d₀ ∑_s μ + ∑_{s.erase v₀} (d - d₀) μ ≤ d₀ (|s| + a) m + (∑_{s.erase v₀} (d - d₀)
  + a (c - d₀)) m = (∑_s d + a c) m` (induction hypothesis with `d - d₀ ≤ c - d₀`). For `s = ∅`
  the right side is `a c m ≥ 0`.
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

/-! ### Operators on the center -/

section Center

variable (ι V E : Type*) [Fintype ι] [DecidableEq V]

/-- An operator on the center letter and the spectator: `X` on the center, the identity on the
partners, `F` on the spectator (`(X ⊗ 1_{ι → V}) ⊗ F`). For `F = 1` this is the paper's `X` "on
the center"; `X ⊗ₖ 1` and `1 ⊗ₖ X` (letters `A × B`) are the two center legs of `eq:leg`. -/
def centerOp (X : Matrix V V ℂ) (F : Matrix E E ℂ) :
    Matrix (FullIdx ι V × E) (FullIdx ι V × E) ℂ :=
  (X ⊗ₖ (1 : Matrix (ι → V) (ι → V) ℂ)) ⊗ₖ F

theorem centerOp_one [DecidableEq E] :
    centerOp ι V E (1 : Matrix V V ℂ) (1 : Matrix E E ℂ) = 1 := by
  simp only [centerOp, Matrix.one_kronecker_one]

theorem centerOp_add_left (X Y : Matrix V V ℂ) (F : Matrix E E ℂ) :
    centerOp ι V E (X + Y) F = centerOp ι V E X F + centerOp ι V E Y F := by
  simp only [centerOp, Matrix.add_kronecker]

theorem centerOp_smul_left (z : ℂ) (X : Matrix V V ℂ) (F : Matrix E E ℂ) :
    centerOp ι V E (z • X) F = z • centerOp ι V E X F := by
  simp only [centerOp, Matrix.smul_kronecker]

theorem centerOp_conjTranspose (X : Matrix V V ℂ) (F : Matrix E E ℂ) :
    (centerOp ι V E X F)ᴴ = centerOp ι V E Xᴴ Fᴴ := by
  simp only [centerOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem centerOp_mul [DecidableEq ι] [Fintype V] [Fintype E] (X Y : Matrix V V ℂ)
    (F G : Matrix E E ℂ) :
    centerOp ι V E X F * centerOp ι V E Y G = centerOp ι V E (X * Y) (F * G) := by
  simp only [centerOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Center

section LetterProj

variable {V : Type*} [DecidableEq V]

/-- The projection onto the letters of `S` (a coordinate subspace of a site, `[L15]`):
`diagonal [v ∈ S]`. -/
def letterProj (S : Finset V) : Matrix V V ℂ :=
  Matrix.diagonal fun v => if v ∈ S then 1 else 0

theorem letterProj_apply (S : Finset V) (v w : V) :
    letterProj S v w = if v = w then (if v ∈ S then 1 else 0) else 0 :=
  Matrix.diagonal_apply _ _ _

end LetterProj

/-! ### Kronecker powers on words -/

section KronPow

variable (κ V : Type*) [Fintype κ]

/-- The Kronecker power `W^{⊗κ}` of a letter matrix on the words `κ → V`: the entry at `(x, y)`
is `∏ j, W (x j) (y j)` (for `κ` empty, the `1 × 1` identity). -/
def kronPow (W : Matrix V V ℂ) : Matrix (κ → V) (κ → V) ℂ :=
  Matrix.of fun x y => ∏ j, W (x j) (y j)

theorem kronPow_apply (W : Matrix V V ℂ) (x y : κ → V) :
    kronPow κ V W x y = ∏ j, W (x j) (y j) :=
  rfl

variable [DecidableEq κ] [Fintype V] [DecidableEq V]

theorem kronPow_mul (W W' : Matrix V V ℂ) :
    kronPow κ V W * kronPow κ V W' = kronPow κ V (W * W') := by
  ext x y
  simp only [Matrix.mul_apply, kronPow_apply]
  rw [Fintype.prod_sum (fun j v => W (x j) v * W' v (y j))]
  exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm

theorem kronPow_one : kronPow κ V (1 : Matrix V V ℂ) = 1 := by
  ext x y
  rw [kronPow_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem kronPow_conjTranspose (W : Matrix V V ℂ) : (kronPow κ V W)ᴴ = kronPow κ V Wᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, kronPow_apply, star_prod]

theorem kronPow_mem_unitaryGroup {W : Matrix V V ℂ} (hW : W ∈ Matrix.unitaryGroup V ℂ) :
    kronPow κ V W ∈ Matrix.unitaryGroup (κ → V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
  rw [Matrix.star_eq_conjTranspose, kronPow_conjTranspose, kronPow_mul,
    ← Matrix.star_eq_conjTranspose, hW, kronPow_one]

/-- A Kronecker power commutes with the permutations of the positions. -/
theorem kronPow_commute_wordMat (W : Matrix V V ℂ) (σ : Equiv.Perm κ) :
    Commute (kronPow κ V W) (SiteFamily.wordMat (V := V) σ) := by
  show kronPow κ V W * SiteFamily.wordMat (V := V) σ =
    SiteFamily.wordMat (V := V) σ * kronPow κ V W
  ext x y
  simp only [Matrix.mul_apply, kronPow_apply, SiteFamily.wordMat_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  have h1 : (∑ z : κ → V, if z ∘ σ = y then ∏ j, W (x j) (z j) else 0) =
      ∏ j, W (x j) (y (σ⁻¹ j)) := by
    rw [Fintype.sum_eq_single (fun j => y (σ⁻¹ j))]
    · rw [if_pos (by ext j; simp)]
    · intro z hz
      rw [if_neg]
      intro hzy
      apply hz
      ext j
      simpa using congrFun hzy (σ⁻¹ j)
  have h2 : (∑ z : κ → V, if x ∘ σ = z then ∏ j, W (z j) (y j) else 0) =
      ∏ j, W (x (σ j)) (y j) := by
    rw [Finset.sum_ite_eq Finset.univ (x ∘ σ) (fun z => ∏ j, W (z j) (y j))]
    simp
  rw [h1, h2]
  exact (Equiv.prod_comp σ fun j => W (x j) (y (σ⁻¹ j))).symm.trans
    (Finset.prod_congr rfl fun j _ => by simp)

end KronPow

/-! ### Site-wise Kronecker powers on the one-hole space -/

section HoleKronPow

variable (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The site-wise action `⊕_i W^{⊗(ι ∖ {i})}` of a letter matrix on the one-hole space: block
diagonal over the hole, the Kronecker power on the remaining sites. For a unitary `W` this is
the change of basis `W` on every remaining site. -/
def holeKronPow (W : Matrix V V ℂ) : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ :=
  Matrix.blockDiagonal' fun i => kronPow {j // j ≠ i} V W

theorem holeKronPow_mul (W W' : Matrix V V ℂ) :
    holeKronPow ι V W * holeKronPow ι V W' = holeKronPow ι V (W * W') := by
  simp only [holeKronPow, ← Matrix.blockDiagonal'_mul, kronPow_mul]

theorem holeKronPow_one : holeKronPow ι V (1 : Matrix V V ℂ) = 1 := by
  simp only [holeKronPow, kronPow_one]
  exact Matrix.blockDiagonal'_one

theorem holeKronPow_conjTranspose (W : Matrix V V ℂ) :
    (holeKronPow ι V W)ᴴ = holeKronPow ι V Wᴴ := by
  simp only [holeKronPow, Matrix.blockDiagonal'_conjTranspose, kronPow_conjTranspose]

theorem holeKronPow_mem_unitaryGroup {W : Matrix V V ℂ} (hW : W ∈ Matrix.unitaryGroup V ℂ) :
    holeKronPow ι V W ∈ Matrix.unitaryGroup (HoleIdx ι V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
  rw [Matrix.star_eq_conjTranspose, holeKronPow_conjTranspose, holeKronPow_mul,
    ← Matrix.star_eq_conjTranspose, hW, holeKronPow_one]

private theorem holeSites_foldr_fst (T : Finset ι) (l : List T) (g : T → V) (c : HoleIdx ι V) :
    (l.foldr (fun j ω => (holeLens ι V j.1).set ω (g j)) c).1 = c.1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, holeLens_set]
    split_ifs
    · exact ih
    · exact ih

private theorem holeSites_lensOn_get_of_not_mem {T : Finset ι} {i : ι} (hi : i ∉ T)
    (y : {j // j ≠ i} → V) :
    ((holeSites ι V).lensOn T).get ⟨i, y⟩ =
      some (fun j : T => y ⟨j.1, fun h => hi (h ▸ j.2)⟩) := by
  rw [SiteFamily.lensOn_get_eq_some_iff]
  intro j
  have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
  simp [holeSites_lens, holeLens_get, hne]

private theorem holeSites_lensOn_get_eq_none_of_mem {T : Finset ι} {i : ι} (hi : i ∈ T)
    (y : {j // j ≠ i} → V) :
    ((holeSites ι V).lensOn T).get ⟨i, y⟩ = none := by
  rw [SiteFamily.lensOn_get_eq_none_iff]
  exact ⟨i, hi, by simp [holeSites_lens, holeLens_get]⟩

private theorem holeSites_lensOn_set_of_not_mem {T : Finset ι} {i : ι} (hi : i ∉ T)
    (y : {j // j ≠ i} → V) (g : T → V) :
    ((holeSites ι V).lensOn T).set ⟨i, y⟩ g =
      ⟨i, fun j => if hj : j.1 ∈ T then g ⟨j.1, hj⟩ else y j⟩ := by
  have hpres : ∀ j : T, (((holeSites ι V).lens j.1).get ⟨i, y⟩).isSome := by
    intro j
    have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
    simp [holeSites_lens, holeLens_get, hne]
  have hfst : (((holeSites ι V).lensOn T).set ⟨i, y⟩ g).1 = i := by
    dsimp only [SiteFamily.lensOn, SiteFamily.writeOn, holeSites_lens]
    split_ifs
    · exact holeSites_foldr_fst ι V T T.attach.toList g ⟨i, y⟩
    · rfl
  have hgetT : ∀ j : T, ((holeSites ι V).lens j.1).get
      (((holeSites ι V).lensOn T).set ⟨i, y⟩ g) = some (g j) := by
    intro j
    have h1 := ((holeSites ι V).lensOn_lawful T).get_set ⟨i, y⟩ g
    rw [holeSites_lensOn_get_of_not_mem ι V hi y, Option.map_some] at h1
    exact ((holeSites ι V).lensOn_get_eq_some_iff.mp h1) j
  have hgetOff : ∀ j : ι, j ∉ T → ((holeSites ι V).lens j).get
      (((holeSites ι V).lensOn T).set ⟨i, y⟩ g) = ((holeSites ι V).lens j).get ⟨i, y⟩ := by
    intro j hj
    have hind : ((holeSites ι V).lensOn T).Indep ((holeSites ι V).lens j) :=
      (holeSites ι V).lensOn_indep_of fun k hk =>
        (holeSites ι V).indep k j (fun h => hj (h ▸ hk))
    exact hind.get_right_set_left ⟨i, y⟩ g
  set d := ((holeSites ι V).lensOn T).set ⟨i, y⟩ g
  obtain ⟨i', z⟩ := d
  dsimp only at hfst
  subst hfst
  refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
  by_cases hj : j.1 ∈ T
  · have h := hgetT ⟨j.1, hj⟩
    simp only [holeSites_lens, holeLens_get, j.2, dite_false, Option.some.injEq] at h
    simp [hj, h]
  · have h := hgetOff j.1 hj
    simp only [holeSites_lens, holeLens_get, j.2, dite_false, Option.some.injEq] at h
    simp [hj, h]

private def liftSubPerm {T : Finset ι} {i : ι} (hi : i ∉ T) (σ : Equiv.Perm T) :
    Equiv.Perm {j : ι // j ≠ i} where
  toFun j :=
    if hj : j.1 ∈ T then
      ⟨(σ ⟨j.1, hj⟩).1, fun h => hi (h ▸ (σ ⟨j.1, hj⟩).2)⟩
    else j
  invFun j :=
    if hj : j.1 ∈ T then
      ⟨(σ⁻¹ ⟨j.1, hj⟩).1, fun h => hi (h ▸ (σ⁻¹ ⟨j.1, hj⟩).2)⟩
    else j
  left_inv j := by
    by_cases hj : j.1 ∈ T
    · simp [hj, (σ ⟨j.1, hj⟩).2]
    · simp [hj]
  right_inv j := by
    by_cases hj : j.1 ∈ T
    · simp [hj]
    · simp [hj]

private theorem holeSites_permAt_apply (T : Finset ι) (σ : Equiv.Perm T) (c d : HoleIdx ι V) :
    (holeSites ι V).permAt T σ c d =
      if hc : c.1 ∈ T then 0
      else if hd : c.1 = d.1 then
        SiteFamily.wordMat (liftSubPerm ι hc σ) c.2 (hd ▸ d.2)
      else 0 := by
  obtain ⟨i, y⟩ := c
  obtain ⟨i', z⟩ := d
  rw [SiteFamily.permAt, TC.Lens.op_apply]
  by_cases hi : i ∈ T
  · rw [dif_pos hi, TC.Lens.link_of_get_left_eq_none (holeSites_lensOn_get_eq_none_of_mem ι V hi y)]
    rfl
  · rw [dif_neg hi]
    by_cases heq : i = i'
    · subst heq
      rw [dif_pos rfl]
      cases hl : ((holeSites ι V).lensOn T).link ⟨i, y⟩ ⟨i, z⟩ with
      | none =>
        rw [Option.elim_none]
        symm
        rw [SiteFamily.wordMat_apply]
        refine if_neg fun hyz => ?_
        have hsome : ((holeSites ι V).lensOn T).link ⟨i, y⟩ ⟨i, z⟩ =
            some (fun j : T => y ⟨j.1, fun h => hi (h ▸ j.2)⟩,
                  fun j : T => z ⟨j.1, fun h => hi (h ▸ j.2)⟩) := by
          rw [TC.Lens.link_eq_some_iff ((holeSites ι V).lensOn_lawful T)]
          refine ⟨holeSites_lensOn_get_of_not_mem ι V hi y, ?_⟩
          rw [holeSites_lensOn_set_of_not_mem ι V hi y]
          refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
          by_cases hj : j.1 ∈ T
          · simp [hj]
          · simp only [hj, dite_false]
            have := congrFun hyz j
            simpa [Function.comp_apply, liftSubPerm, hj] using this
        rw [hl] at hsome; cases hsome
      | some p =>
        obtain ⟨g1, g2⟩ := p
        obtain ⟨hget, hset⟩ := (TC.Lens.link_eq_some_iff ((holeSites ι V).lensOn_lawful T)).mp hl
        have hg1 : g1 = fun j : T => y ⟨j.1, fun h => hi (h ▸ j.2)⟩ :=
          Option.some.inj (hget.symm.trans (holeSites_lensOn_get_of_not_mem ι V hi y))
        have hg2 : g2 = fun j : T => z ⟨j.1, fun h => hi (h ▸ j.2)⟩ := by
          have h2 := ((holeSites ι V).lensOn_lawful T).get_set ⟨i, y⟩ g2
          rw [hset, holeSites_lensOn_get_of_not_mem ι V hi z, hget, Option.map_some,
            Option.some.injEq] at h2
          exact h2.symm
        have hoff : ∀ j : {j // j ≠ i}, j.1 ∉ T → y j = z j := by
          intro j hj
          rw [holeSites_lensOn_set_of_not_mem ι V hi y] at hset
          have := congrFun (eq_of_heq (Sigma.mk.inj hset).2) j
          simpa [hj] using this
        subst hg1 hg2
        rw [Option.elim_some, SiteFamily.wordMat_apply, SiteFamily.wordMat_apply]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h; funext j
          change y (liftSubPerm ι hi σ j) = z j
          by_cases hj : j.1 ∈ T
          · have := congrFun h ⟨j.1, hj⟩
            simpa [Function.comp_apply, liftSubPerm, hj] using this
          · simp only [liftSubPerm, Equiv.coe_fn_mk, hj, dite_false]
            exact hoff j hj
        · intro h; funext ⟨j, hj⟩
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          have := congrFun h ⟨j, hji⟩
          simpa [Function.comp_apply, liftSubPerm, hj] using this
    · rw [dif_neg heq]
      cases hl : ((holeSites ι V).lensOn T).link ⟨i, y⟩ ⟨i', z⟩ with
      | none => rfl
      | some p =>
        obtain ⟨g1, g2⟩ := p
        obtain ⟨_, hset⟩ := (TC.Lens.link_eq_some_iff ((holeSites ι V).lensOn_lawful T)).mp hl
        rw [holeSites_lensOn_set_of_not_mem ι V hi y] at hset
        exact absurd (Sigma.mk.inj hset).1 heq

/-- A site-wise power commutes with the (anti)symmetrizer of every set of sites of the one-hole
space (zero convention: both products vanish on the summands whose hole lies in `T`). -/
theorem holeKronPow_commute_symProjAt (W : Matrix V V ℂ) (t : Bool) (T : Finset ι) :
    Commute (holeKronPow ι V W) ((holeSites ι V).symProjAt t T) := by
  have hperm : ∀ σ : Equiv.Perm T,
      Commute (holeKronPow ι V W) ((holeSites ι V).permAt T σ) := by
    intro σ
    show holeKronPow ι V W * (holeSites ι V).permAt T σ =
      (holeSites ι V).permAt T σ * holeKronPow ι V W
    ext ⟨i, y⟩ ⟨i', z⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    by_cases hi : i ∈ T
    · trans (0 : ℂ)
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases h : i = k
        · subst h
          rw [holeSites_permAt_apply, dif_pos hi, mul_zero]
        · simp [holeKronPow, Matrix.blockDiagonal'_apply, h]
      · symm
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
        rw [holeSites_permAt_apply, dif_pos hi, zero_mul]
    · by_cases heq : i = i'
      · subst heq
        rw [Fintype.sum_eq_single i (fun k hk => Finset.sum_eq_zero fun u _ => by
            simp [holeKronPow, Matrix.blockDiagonal'_apply, Ne.symm hk])]
        rw [Fintype.sum_eq_single i (fun k hk => Finset.sum_eq_zero fun u _ => by
            simp [holeSites_permAt_apply, hi, Ne.symm hk])]
        have hL : (∑ u : {j // j ≠ i} → V,
            holeKronPow ι V W ⟨i, y⟩ ⟨i, u⟩ * (holeSites ι V).permAt T σ ⟨i, u⟩ ⟨i, z⟩) =
            ((kronPow {j // j ≠ i} V W * SiteFamily.wordMat (liftSubPerm ι hi σ) :
              Matrix ({j // j ≠ i} → V) ({j // j ≠ i} → V) ℂ)) y z := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [holeKronPow, Matrix.blockDiagonal'_apply, holeSites_permAt_apply, hi]
        have hR : (∑ u : {j // j ≠ i} → V,
            (holeSites ι V).permAt T σ ⟨i, y⟩ ⟨i, u⟩ * holeKronPow ι V W ⟨i, u⟩ ⟨i, z⟩) =
            ((SiteFamily.wordMat (liftSubPerm ι hi σ) * kronPow {j // j ≠ i} V W :
              Matrix ({j // j ≠ i} → V) ({j // j ≠ i} → V) ℂ)) y z := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [holeKronPow, Matrix.blockDiagonal'_apply, holeSites_permAt_apply, hi]
        rw [hL, hR, (kronPow_commute_wordMat {j // j ≠ i} V W (liftSubPerm ι hi σ)).eq]
      · trans (0 : ℂ)
        · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
          by_cases h : i = k
          · subst h
            rw [holeSites_permAt_apply, dif_neg hi, dif_neg heq, mul_zero]
          · simp [holeKronPow, Matrix.blockDiagonal'_apply, h]
        · symm
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => ?_
          by_cases h : i = k
          · subst h
            simp [holeKronPow, Matrix.blockDiagonal'_apply, heq]
          · simp [holeSites_permAt_apply, hi, h]
  rw [(holeSites ι V).symProjAt_eq_sum t T]
  exact ((Commute.sum_right Finset.univ _ _ fun σ _ =>
    (hperm σ).smul_right (SiteFamily.twist t σ))).smul_right _

/-- **Covariance of the insertion.** For a unitary `W`, inserting after the site-wise change of
basis `W` is the change of basis `W̄` on the center and `W` on all partners after inserting:
`V W^{⊗} = (W̄ ⊗ W^{⊗}) V` (because `(W̄ ⊗ W)|Φ⟩ = |Φ⟩`). -/
theorem insertV_mul_holeKronPow {W : Matrix V V ℂ} (hW : W ∈ Matrix.unitaryGroup V ℂ) :
    insertV ι V * holeKronPow ι V W = (W.map star ⊗ₖ kronPow ι V W) * insertV ι V := by
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hW)
  ext ⟨x₀, x⟩ ⟨i, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ m : HoleIdx ι V, insertV ι V (x₀, x) m * holeKronPow ι V W m ⟨i, y⟩) =
      if x₀ = x i then
        ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)
      else 0 := by
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i (fun k hk => Finset.sum_eq_zero fun u _ => by
      simp [holeKronPow, Matrix.blockDiagonal'_apply, hk])]
    simp only [holeKronPow, Matrix.blockDiagonal'_apply, dite_true, insertV_apply, kronPow_apply]
    by_cases hxi : x₀ = x i
    · rw [if_pos hxi]
      rw [Fintype.sum_eq_single (fun j : {j // j ≠ i} => x j.1)]
      · simp [hxi]
      · intro u hu
        have : ¬ ∀ (a : ι) (b : a ≠ i), x a = u ⟨a, b⟩ :=
          fun h => hu (funext fun j => (h j.1 j.2).symm)
        simp [hxi, this]
    · simp [hxi]
  have hR : (∑ p : FullIdx ι V, (W.map star ⊗ₖ kronPow ι V W) (x₀, x) p * insertV ι V p ⟨i, y⟩) =
      if x₀ = x i then
        ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)
      else 0 := by
    rw [Fintype.sum_prod_type]
    let x' : V → (ι → V) := fun v j => if hj : j = i then v else y ⟨j, hj⟩
    have hinner : ∀ x₀' : V,
        (∑ z : ι → V, (W.map star ⊗ₖ kronPow ι V W) (x₀, x) (x₀', z) * insertV ι V (x₀', z) ⟨i, y⟩) =
        (W.map star ⊗ₖ kronPow ι V W) (x₀, x) (x₀', x' x₀') *
          ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ := by
      intro x₀'
      rw [Fintype.sum_eq_single (x' x₀')]
      · have hcond : x₀' = x' x₀' i ∧ ∀ j : {j // j ≠ i}, x' x₀' j.1 = y j :=
          ⟨by simp [x'], fun j => by simp [x', j.2]⟩
        rw [insertV_apply, if_pos hcond]
      · intro z hz
        rw [insertV_apply, if_neg]
        · ring
        · rintro ⟨h1, h2⟩
          dsimp only at h1 h2
          apply hz; funext j
          by_cases hj : j = i
          · subst hj; simpa [x'] using h1.symm
          · simpa [x', hj] using h2 ⟨j, hj⟩
    simp_rw [hinner, Matrix.kroneckerMap_apply, Matrix.map_apply, kronPow_apply]
    have hprod : ∀ x₀' : V,
        (∏ j : ι, W (x j) (x' x₀' j)) =
          W (x i) x₀' * ∏ j : {j // j ≠ i}, W (x j.1) (y j) := by
      intro x₀'
      rw [Fintype.prod_eq_mul_prod_compl i (fun j => W (x j) (x' x₀' j))]
      congr 1
      · simp [x']
      · rw [Finset.prod_subtype ({i}ᶜ : Finset ι) (p := fun j : ι => j ≠ i) (by simp)]
        exact Finset.prod_congr rfl fun j _ => by simp [x', j.2]
    simp_rw [hprod]
    calc ∑ x₀' : V, star (W x₀ x₀') * (W (x i) x₀' * ∏ j : {j // j ≠ i}, W (x j.1) (y j)) *
            ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹
        = (∑ x₀' : V, W (x i) x₀' * star (W x₀ x₀')) *
            (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₀' _ => by ring
      _ = (W * Wᴴ) (x i) x₀ *
            (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = (1 : Matrix V V ℂ) (x i) x₀ *
            (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)) := by
          rw [hWW]
      _ = if x₀ = x i then
            ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * ∏ j : {j // j ≠ i}, W (x j.1) (y j)
          else 0 := by
          by_cases h : x₀ = x i <;> simp [Matrix.one_apply, h, eq_comm]
  rw [hL, hR]

section Spectator

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- A site-wise power (next to a spectator) maps every sector of the one-hole space into
itself. -/
theorem holeKronPow_kronecker_mapsTo (W : Matrix V V ℂ) (t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ)))
      (holeSectorE ι V E t a) (holeSectorE ι V E t a) := by
  intro ψ hψ
  rw [SetLike.mem_coe, holeSectorE, SiteFamily.mem_sector_iff_forall] at hψ ⊢
  intro T hT hTc
  have hcomm : (holeSitesE ι V E).symProjAt t T * (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ)) =
      (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ)) * (holeSitesE ι V E).symProjAt t T := by
    rw [holeSitesE_symProjAt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, (holeKronPow_commute_symProjAt ι V W t T).eq]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hcomm,
    ← Matrix.mulVec_mulVec, hψ T hT hTc, Matrix.mulVec_zero]

/-- A map `G : E → E'` of the spectator keeps the sectors (the sites are untouched). -/
theorem one_kronecker_mapsTo_holeSectorE {E' : Type*} [Fintype E'] [DecidableEq E']
    (G : Matrix E' E ℂ) (t : Bool) (a : ℕ) :
    Set.MapsTo (Matrix.toEuclideanLin ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ G))
      (holeSectorE ι V E t a) (holeSectorE ι V E' t a) := by
  intro ψ hψ
  rw [SetLike.mem_coe, holeSectorE, SiteFamily.mem_sector_iff_forall] at hψ ⊢
  intro T hT hTc
  have hcomm : (holeSitesE ι V E').symProjAt t T *
        ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ G) =
      ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ G) *
        (holeSitesE ι V E).symProjAt t T := by
    rw [holeSitesE_symProjAt, holeSitesE_symProjAt, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hcomm,
    ← Matrix.mulVec_mulVec, hψ T hT hTc, Matrix.mulVec_zero]

/-- The insertion commutes with maps of the spectator. -/
theorem insertVE_mul_one_kronecker {E' : Type*} [Fintype E'] [DecidableEq E']
    (G : Matrix E' E ℂ) :
    insertVE ι V E' * ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ G) =
      ((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ G) * insertVE ι V E := by
  simp only [insertVE, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Diagonalising the center operator.** For a unitary `U`, conjugating
`V† (X_c ⊗ F) V` by the site-wise power of `Ū` (next to the spectator) replaces `X` by
`U† X U`. With `U` the eigenvector unitary of a Hermitian `X` the right side has a diagonal
center operator. -/
theorem holeKronPow_conj_gram {U : Matrix V V ℂ} (hU : U ∈ Matrix.unitaryGroup V ℂ)
    (X : Matrix V V ℂ) (F : Matrix E E ℂ) :
    (holeKronPow ι V (U.map star) ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
        ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) *
        (holeKronPow ι V (U.map star) ⊗ₖ (1 : Matrix E E ℂ)) =
      (insertVE ι V E)ᴴ * centerOp ι V E (Uᴴ * X * U) F * insertVE ι V E := by
  set W : Matrix V V ℂ := U.map star
  have hW : W ∈ Matrix.unitaryGroup V ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    ext i j
    have h := congrFun (congrFun hUU j) i
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.one_apply, star_star, W] at h ⊢
    calc ∑ k : V, star (U i k) * U j k
        = if j = i then 1 else 0 := by
          convert h using 2 with k
          ring
      _ = if i = j then 1 else 0 := by simp [eq_comm]
  have hWstar : W.map star = U := by
    ext i j; simp [W]
  have hR : (kronPow ι V W)ᴴ * kronPow ι V W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (kronPow_mem_unitaryGroup ι V hW)
  have hcov : insertVE ι V E * (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ)) =
      ((U ⊗ₖ kronPow ι V W) ⊗ₖ (1 : Matrix E E ℂ)) * insertVE ι V E := by
    rw [insertVE, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    rw [insertV_mul_holeKronPow ι V hW, hWstar]
  have hcovH : (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (insertVE ι V E)ᴴ =
      (insertVE ι V E)ᴴ * ((U ⊗ₖ kronPow ι V W) ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcov]
  calc (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
          ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) *
          (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ))
      = ((holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (insertVE ι V E)ᴴ) * centerOp ι V E X F *
          (insertVE ι V E * (holeKronPow ι V W ⊗ₖ (1 : Matrix E E ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (insertVE ι V E)ᴴ *
          (((U ⊗ₖ kronPow ι V W) ⊗ₖ (1 : Matrix E E ℂ))ᴴ * centerOp ι V E X F *
            ((U ⊗ₖ kronPow ι V W) ⊗ₖ (1 : Matrix E E ℂ))) *
          insertVE ι V E := by
        rw [hcovH, hcov]
        simp only [Matrix.mul_assoc]
    _ = (insertVE ι V E)ᴴ * centerOp ι V E (Uᴴ * X * U) F * insertVE ι V E := by
        congr 2
        simp only [centerOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hR]

end Spectator

end HoleKronPow

/-! ### The finite layer cake -/

namespace LAppLegAAux

/-- **Finite layer cake** (`[L15]` step (1), "integrate the spectral projections"): if every
nonempty subset sum of the weights `μ` is at most `(|S| + a) m`, then for `0 ≤ d ≤ c`,
`∑ d v μ v ≤ (∑ d v + a c) m`. (`μ` may take any sign; `0 ≤ a, c, m` cover `s = ∅`.) -/
theorem sum_mul_le_of_subset_sum_le {α : Type*} [DecidableEq α] (s : Finset α) {μ d : α → ℝ}
    {a c m : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 ≤ m) (hd0 : ∀ v ∈ s, 0 ≤ d v)
    (hdc : ∀ v ∈ s, d v ≤ c)
    (hS : ∀ S ⊆ s, S.Nonempty → ∑ v ∈ S, μ v ≤ ((S.card : ℝ) + a) * m) :
    ∑ v ∈ s, d v * μ v ≤ (∑ v ∈ s, d v + a * c) * m := by
  induction s using Finset.strongInduction generalizing d c with
  | H s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨v₀, hv₀, hmin⟩ := s.exists_min_image d hne
      set d₀ := d v₀
      have hd₀0 : 0 ≤ d₀ := hd0 v₀ hv₀
      have hd₀c : d₀ ≤ c := hdc v₀ hv₀
      have hss : s.erase v₀ ⊂ s := Finset.erase_ssubset hv₀
      have hih := ih (s.erase v₀) hss (d := fun v => d v - d₀) (c := c - d₀)
        (sub_nonneg.mpr hd₀c)
        (fun v hv => sub_nonneg.mpr (hmin v (Finset.mem_of_mem_erase hv)))
        (fun v hv => sub_le_sub_right (hdc v (Finset.mem_of_mem_erase hv)) d₀)
        (fun S hSsub hSne => hS S (hSsub.trans (Finset.erase_subset v₀ s)) hSne)
      have hsplit : ∑ v ∈ s, d v * μ v =
          d₀ * (∑ v ∈ s, μ v) + ∑ v ∈ s.erase v₀, (d v - d₀) * μ v := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun v => d v * μ v) hv₀,
          ← Finset.add_sum_erase s (fun v => d₀ * μ v) hv₀]
        have : ∑ x ∈ s.erase v₀, (d x - d₀) * μ x =
            ∑ x ∈ s.erase v₀, d x * μ x - ∑ x ∈ s.erase v₀, d₀ * μ x := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => sub_mul _ _ _
        rw [this]; ring
      have hsum_d : d₀ * (s.card : ℝ) + ∑ v ∈ s.erase v₀, (d v - d₀) = ∑ v ∈ s, d v := by
        rw [← Finset.add_sum_erase s d hv₀]
        have hcard : (s.card : ℝ) = 1 + ((s.erase v₀).card : ℝ) := by
          have := Finset.card_erase_add_one hv₀
          have h' : ((s.erase v₀).card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast this
          linarith
        have hsub : ∑ v ∈ s.erase v₀, (d v - d₀) =
            ∑ v ∈ s.erase v₀, d v - ((s.erase v₀).card : ℝ) * d₀ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hcard, hsub]; ring
      have htop : d₀ * ∑ v ∈ s, μ v ≤ d₀ * (((s.card : ℝ) + a) * m) :=
        mul_le_mul_of_nonneg_left (hS s (Finset.Subset.refl s) hne) hd₀0
      calc ∑ v ∈ s, d v * μ v
          = d₀ * (∑ v ∈ s, μ v) + ∑ v ∈ s.erase v₀, (d v - d₀) * μ v := hsplit
        _ ≤ d₀ * (((s.card : ℝ) + a) * m) +
              (∑ v ∈ s.erase v₀, (d v - d₀) + a * (c - d₀)) * m := add_le_add htop hih
        _ = (d₀ * (s.card : ℝ) + ∑ v ∈ s.erase v₀, (d v - d₀) + a * c) * m := by ring
        _ = (∑ v ∈ s, d v + a * c) * m := by rw [hsum_d]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty, zero_add]
      positivity

end LAppLegAAux

end

end Indefinite.LApp
