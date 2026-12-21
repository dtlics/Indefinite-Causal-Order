import Indefinite.LAppSymSectorsA
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Symmetrizer sums and the sectors `𝒢_a = ker N_{a+1}` (`[L6a]`–`[L6c]`)

Tier C module `LAppSymSectors` (row `LAppSymSectors` of Tier C outline, Part 5.6). The
first part (`LAppSymSectorsA`: site families `SiteFamily`, the joint field `lensOn` of a set of
sites, the local (anti)symmetrizers `symMat` and the operators `permAt`, `symProjAt`) is imported
and re-exported; consumers import only this file.

**Paper.** Appendix C (`locations.tex`), subsection `app:port`. The sectors of `eq:portbound`
("first row at most `a`", "first column at most `a'`") are defined without Schur–Weyl duality as
kernels of symmetrizer sums: "the sum of the `a`-site symmetrizers dominates the projection onto
these sectors. The sum is central"; "the antisymmetrizers do the same for the first column"; and
for `eq:jointrow`, "the joint projections on nested or disjoint intervals commute". Appendix C,
subsection `app:sequences`: "Each change increases the relevant first rows and columns by at most
one" (`[L6b]`).

**Plan.** lower-bound appendix outline: Def B.5, `[L6]` with the elementary companions (a)–(c) and
their proofs (Part "proof notes", `[L6]`), §5.1 entry `LAppSymSectors`, flag FL9 ("sectors as
`ker N_{a+1}` (elementary)"); uses in `[L8]`(1) (`I - P_{𝒢_{a-1}} ⪯ N_a`), `[L9]` (joint list,
dyadic intervals), `[L15]`, and in §5.3 `LAppExceptional`, `LAppChangeOps`, `LAppDyadic`.
Tier C outline: Part 5.6 (row `LAppSymSectors`), Part 5.11 (`PBTFirstRow`).

## Names (plan → Lean)

| plan | here |
|---|---|
| sites `Finset (Addr L)` of a register layout `ℛ` | `sites : Finset ι` of a `F : SiteFamily Ω ι V`; `F = SiteFamily.ofRegs ℛ` |
| `symProjAt S` (`Π^{sym}_S ⊗ I`) | `F.symProjAt false S` |
| antisymmetrizer of `S` (Def B.5, `𝒢'`) | `F.symProjAt true S` |
| `Nsym a sites` | `F.Nsym false a sites` (`F.Nsym true a sites` for the columns) |
| `sector a sites` (`𝒢_a = ker N_{a+1}`) | `F.sector false a sites : Submodule ℂ (EuclideanSpace ℂ Ω)` |
| `𝒢'_{a'}` | `F.sector true a' sites` |
| `kerProj (Nsym a sites)` | `nullProj (F.Nsym t a sites)`; `F.sectorProj t a sites = nullProj (F.Nsym t (a + 1) sites)` |
| `Nsym_nonneg`, `Nsym_commute_perm` | same names (`Nsym_posSemidef`, `Nsym_commute_symProjAt` too) |
| `one_sub_kerProj_le` `[L6a]` | `one_sub_kerProj_le` (and `one_sub_sectorProj_le`) |
| `insert_mapsTo_sector`, `contract_mapsTo_sector` `[L6b]` | same names; general form `mapsTo_sector` |
| `kerProj_commute_nested` `[L6c]` | same name (and `sectorProj_commute_nested`) |

`nullProj A = cfc 1_{0} A` is the projection onto `ker A` for Hermitian `A`. It agrees with
`TC.kerProj A` of `TCFunCalc`: `TC.kerProj A = TC.specProj A 0`, and both unfold to
`cfc (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) A`. (This module may not import `TCFunCalc`, and a
second `kerProj` in `Indefinite.LApp` would be ambiguous with `TC.kerProj` where both namespaces
are open.)

## Conventions

* `t : Bool` selects symmetrizers (`false`, first rows) or antisymmetrizers (`true`, first
  columns); every statement holds for both, and the commutation statements for mixed twists.
* Zero convention: a site absent from a configuration ("sites with the wrong tag contribute
  zero") kills every `symProjAt` containing it; such configurations lie in every sector.
* `𝒢_a = F.sector t a sites = ker N_{a+1}`, so `a` is the bound on the first row (column).
  `N_0 = 1` (`Nsym_zero`); `N_a = 0` once `a > |sites|` (`Nsym_eq_zero_of_card_lt`), hence
  `𝒢_a = ⊤` once `a ≥ |sites|` (`sector_eq_top_of_card_le`).
* Vectors: `EuclideanSpace ℂ Ω`, matrices act by `Matrix.toEuclideanLin`; `mem_sector_iff` and
  `mem_sector_iff_forall` translate to `*ᵥ` on `WithLp.ofLp ψ`.

## Main statements

* `[L6a]`: `Nsym_posSemidef`, `Nsym_nonneg`, `Nsym_commute_perm` (`N_a` commutes with the
  permutations of the sites), `Nsym_commute_symProjAt`, `Nsym_spectrum` (nonzero eigenvalues are
  `≥ 1`), `one_sub_kerProj_le : 1 - nullProj (N_a) ≤ N_a`, `one_sub_sectorProj_le`.
* `[L6b]`: `mapsTo_sector` (an operator `X : Ω → Ω'` intertwining the (anti)symmetrizers of the
  common sites maps `𝒢_a(sites)` into `𝒢_{a+c}(sites')` when at most `c` sites are new), with the
  cases `insert_mapsTo_sector` (one new site: `a ↦ a + 1`) and `contract_mapsTo_sector` (no new
  site: `a ↦ a`).
* `[L6c]`: `Nsym_commute_nested`, `kerProj_commute_nested`, `sectorProj_commute_nested` (nested or
  disjoint site sets, any twists and sizes).
* Sector projections: `sectorProj_isHermitian`, `sectorProj_mul_self`, `Nsym_mul_sectorProj`,
  `mem_sector_iff_sectorProj`, `range_sectorProj`, `sectorProj_commute_perm`,
  `commute_op_sectorProj`.
* Relabelling: `comap_Nsym`, `comap_sector` (for example the remaining sites `[k] ∖ {i}` as a
  `comap` along `Function.Embedding.subtype`).

## Use by the consumers

* `LAppExceptional` (`[L8]`, `[L9]`): `one_sub_kerProj_le` (with `a ≥ 1`;
  `nullProj (N_a) = sectorProj (a - 1)`), linearity of the expectation over
  `Nsym_def`, `symProjAt` of `a` sites with the trace `trace_symMat_false` (QIT bridge
  `symMat_false_submatrix_tensorPowerEquiv`); the joint list is `SiteFamily.joint ℛ`
  (`V = Dat k × Dat k`, dimension `N = 4^k`).
* `LAppPortBound`, `PBTFirstRow`, `PBTOneHole`: `SiteFamily.tensor (Fin k) (Fin h)` (or its
  `comap` to the remaining sites `[k] ∖ {i}`), `sector`, `mem_sector_iff_forall`,
  `tensor_symProjAt`; the insertion and contraction maps through `insert_mapsTo_sector`,
  `contract_mapsTo_sector` (rectangular `X`, two families on the same sites).
* `LAppChangeOps`, `LAppDyadic`: `sectorProj`, `kerProj_commute_nested`,
  `sectorProj_commute_perm`, `commute_op_sectorProj` (operators on other registers),
  `ofRegs_permAt_swap` (register swaps are site permutations).

## Proof routes

* `Nsym_commute_perm`: `permAt_mul_symProjAt` gives `P_σ N_a = (∑_T Π_{σ(T)}) P_σ`, and
  `T ↦ T.map (ofSubtype σ)` permutes `sites.powersetCard a` (`ofSubtype σ` maps `sites` onto
  itself since `S ⊆ sites`; `Finset.sum_nbij'` with the inverse permutation).
* `Nsym_spectrum` (`[L6a]` of the plan): let `N w = μ w`, `μ ≠ 0`. Some summand has
  `Π_T w ≠ 0` (else `N w = 0`). `Π_T` commutes with `N` (`Nsym_commute_symProjAt`), so
  `u = Π_T w` is a `μ`-eigenvector, and `μ ‖u‖² = ⟨u, N u⟩ ≥ ⟨u, Π_T u⟩ = ‖u‖²`
  (`symProjAt_le_Nsym`, `Π_T u = u`); hence `μ ≥ 1` (`Matrix.IsHermitian.eigenvalues`, or
  `spectrum.mem_iff` with `Module.End.hasEigenvalue_iff_mem_spectrum`).
* `one_sub_nullProj_le_of_spectrum`: `1 - nullProj A = cfc (1 - 1_{0}) A ≤ cfc id A = A` by
  `cfc_mono` on the (finite) spectrum (`Matrix.finite_real_spectrum` for continuity).
* `Nsym_mulVec_eq_zero_iff`: `⟨v, N v⟩ = ∑_T ‖Π_T v‖²` (`Π_T = Π_Tᴴ Π_T`); a sum of nonnegative
  reals vanishes iff every term does (`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`).
* `mapsTo_sector`: for `T' ⊆ sites'` with `|T'| = a + c + 1`, `|T' ∩ sites| ≥ a + 1`
  (`Finset.card_sdiff_add_card_inter`, `|T' \ sites| ≤ |sites' \ sites| ≤ c`); pick
  `T ⊆ T' ∩ sites` with `|T| = a + 1` (`Finset.exists_subset_card_eq`); then
  `Π'_{T'} X ψ = Π'_{T'} Π'_T X ψ = Π'_{T'} X Π_T ψ = 0` (`symProjAt_mul_symProjAt_of_subset`).
* `sector_mono`: `mapsTo_sector` with `X = 1` (or directly, by absorption).
* `nullProj_*`: as `TC.kerProj` in `TCFunCalc` (`cfc_mul`, `cfc_congr`, continuity on the
  finite spectrum, `cfc_apply_of_not_predicate` when `A` is not Hermitian).
* `comap_Nsym`: `comap_symProjAt` and `Finset.powersetCard_map` (`Finset.sum_map`).
* `range_sectorProj`: `mem_sector_iff_sectorProj` and `sectorProj_mul_self` (a vector in the
  range is fixed; a fixed vector is its own image).
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

/-! ### The kernel projection -/

section NullProj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projection onto the kernel of a Hermitian matrix: `cfc 1_{0} A` (it is `0` when `A` is
not Hermitian). The same `cfc` term as `TC.kerProj A` of `TCFunCalc` (the plan's `kerProj`). -/
def nullProj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) A

theorem nullProj_isHermitian (A : Matrix n n ℂ) : (nullProj A).IsHermitian :=
  (cfc_predicate _ A : IsSelfAdjoint (nullProj A))

theorem nullProj_mul_self (A : Matrix n n ℂ) : nullProj A * nullProj A = nullProj A := by
  rw [nullProj, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ => ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- `A Π_ker = 0` (no hypothesis: for a non-Hermitian `A` the projection is `0`). -/
theorem mul_nullProj (A : Matrix n n ℂ) : A * nullProj A = 0 := by
  by_cases hA : A.IsHermitian
  · rw [nullProj]
    conv_lhs => arg 1; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    have h0 : cfc (fun x : ℝ => x * if x = 0 then (1 : ℝ) else 0) A =
        cfc (fun _ : ℝ => (0 : ℝ)) A :=
      cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]
    rw [h0, cfc_const 0 A hA.isSelfAdjoint, map_zero]
  · have h0 : nullProj A = 0 := cfc_apply_of_not_predicate _ hA
    rw [h0, Matrix.mul_zero]

theorem nullProj_mul (A : Matrix n n ℂ) : nullProj A * A = 0 := by
  by_cases hA : A.IsHermitian
  · have h := congrArg Matrix.conjTranspose (mul_nullProj A)
    rwa [Matrix.conjTranspose_mul, (nullProj_isHermitian A).eq, hA.eq,
      Matrix.conjTranspose_zero] at h
  · have h0 : nullProj A = 0 := cfc_apply_of_not_predicate _ hA
    rw [h0, Matrix.zero_mul]

theorem nullProj_posSemidef (A : Matrix n n ℂ) : (nullProj A).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (nullProj A)
  rwa [(nullProj_isHermitian A).eq, nullProj_mul_self] at h

theorem nullProj_le_one (A : Matrix n n ℂ) : nullProj A ≤ 1 := by
  by_cases hA : A.IsHermitian
  · have h1 : (1 : Matrix n n ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      rw [cfc_const 1 A hA.isSelfAdjoint, map_one]
    rw [nullProj, h1]
    exact cfc_mono (fun x _ => by by_cases hx : x = 0 <;> simp [hx])
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  · have h0 : nullProj A = 0 := cfc_apply_of_not_predicate _ hA
    rw [h0]
    exact zero_le_one

/-- For Hermitian `A`, the vectors fixed by `Π_ker` are the kernel of `A`. -/
theorem nullProj_mulVec_eq_self_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    nullProj A *ᵥ v = v ↔ A *ᵥ v = 0 := by
  constructor
  · intro hv
    rw [← hv, Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec]
  · intro hv
    have h1 : (1 : Matrix n n ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      rw [cfc_const 1 A hA.isSelfAdjoint, map_one]
    have hfac : nullProj A - 1 = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else -x⁻¹) A * A := by
      rw [nullProj, h1]
      conv_rhs => arg 2; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
      rw [← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _),
        ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
      refine cfc_congr fun x _ => ?_
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    have hz : (nullProj A - 1) *ᵥ v = 0 := by
      rw [hfac, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
    exact hz

theorem nullProj_commute {A B : Matrix n n ℂ} (h : Commute A B) : Commute (nullProj A) B :=
  h.cfc_real _

theorem nullProj_commute_nullProj {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (nullProj A) (nullProj B) :=
  ((h.cfc_real (fun x : ℝ => if x = 0 then (1 : ℝ) else 0)).symm.cfc_real
    (fun x : ℝ => if x = 0 then (1 : ℝ) else 0)).symm

/-- If every nonzero eigenvalue of the Hermitian matrix `A` is at least `1`, then
`I - Π_ker A ⪯ A`. -/
theorem one_sub_nullProj_le_of_spectrum {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x ∈ spectrum ℝ A, x = 0 ∨ 1 ≤ x) : 1 - nullProj A ≤ A := by
  have h1 : (1 : Matrix n n ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) A := by
    rw [cfc_const 1 A hA.isSelfAdjoint, map_one]
  conv_rhs => rw [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [nullProj, h1, ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_mono (fun x hx => ?_) (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)
  rcases h x hx with rfl | hx1
  · simp
  · have hne : x ≠ 0 := by linarith
    simp [hne, hx1]

end NullProj

namespace SiteFamily

variable {Ω ι V : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι] [Fintype V] [DecidableEq V]
  (F : SiteFamily Ω ι V)

/-! ### The sums `N_a` -/

/-- `N_a(sites) = ∑_{T ⊆ sites, |T| = a} Π_T ⊗ I`: the sum of the `a`-site symmetrizers
(`t = false`) or antisymmetrizers (`t = true`) of the sites `sites` (plan `Nsym a sites`,
Def B.5). -/
def Nsym (t : Bool) (a : ℕ) (sites : Finset ι) : Matrix Ω Ω ℂ :=
  ∑ T ∈ sites.powersetCard a, F.symProjAt t T

/-- The sector `𝒢_a(sites) = ker N_{a+1}(sites)`: "first row at most `a`" (`t = false`) or
"first column at most `a`" (`t = true`) on the sites `sites` (plan `sector a sites`,
Def B.5). -/
def sector (t : Bool) (a : ℕ) (sites : Finset ι) : Submodule ℂ (EuclideanSpace ℂ Ω) :=
  LinearMap.ker (Matrix.toEuclideanLin (F.Nsym t (a + 1) sites))

/-- The orthogonal projection onto the sector `𝒢_a(sites)`: `Π_ker N_{a+1}(sites)`. -/
def sectorProj (t : Bool) (a : ℕ) (sites : Finset ι) : Matrix Ω Ω ℂ :=
  nullProj (F.Nsym t (a + 1) sites)

theorem Nsym_def (t : Bool) (a : ℕ) (sites : Finset ι) :
    F.Nsym t a sites = ∑ T ∈ sites.powersetCard a, F.symProjAt t T := rfl

theorem sectorProj_def (t : Bool) (a : ℕ) (sites : Finset ι) :
    F.sectorProj t a sites = nullProj (F.Nsym t (a + 1) sites) := rfl

/-- `[L6a]`: `N_a ⪰ 0` (a sum of projections). -/
theorem Nsym_posSemidef (t : Bool) (a : ℕ) (sites : Finset ι) : (F.Nsym t a sites).PosSemidef :=
  Matrix.posSemidef_sum _ fun T _ => F.symProjAt_posSemidef t T

/-- `[L6a]`: `0 ≤ N_a` (Loewner order, scope `MatrixOrder`). -/
theorem Nsym_nonneg (t : Bool) (a : ℕ) (sites : Finset ι) : 0 ≤ F.Nsym t a sites :=
  (F.Nsym_posSemidef t a sites).nonneg

theorem Nsym_isHermitian (t : Bool) (a : ℕ) (sites : Finset ι) : (F.Nsym t a sites).IsHermitian :=
  (F.Nsym_posSemidef t a sites).isHermitian

theorem Nsym_zero (t : Bool) (sites : Finset ι) : F.Nsym t 0 sites = 1 := by
  rw [Nsym_def, Finset.powersetCard_zero, Finset.sum_singleton, symProjAt_empty]

theorem Nsym_eq_zero_of_card_lt (t : Bool) {a : ℕ} {sites : Finset ι} (h : sites.card < a) :
    F.Nsym t a sites = 0 := by
  rw [Nsym_def, Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

/-- Each summand is dominated by the sum: `Π_T ⪯ N_{|T|}(sites)` for `T ⊆ sites`. -/
theorem symProjAt_le_Nsym (t : Bool) {T sites : Finset ι} (hT : T ⊆ sites) :
    F.symProjAt t T ≤ F.Nsym t T.card sites := by
  rw [Matrix.le_iff, Nsym_def]
  have hmem : T ∈ sites.powersetCard T.card := Finset.mem_powersetCard.mpr ⟨hT, rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun T' _ => F.symProjAt_posSemidef t T'

/-- `[L6a]`: `N_a(sites)` commutes with the permutations of any subset of the sites ("the sum is
central"). -/
theorem Nsym_commute_perm (t : Bool) (a : ℕ) {S sites : Finset ι} (hS : S ⊆ sites)
    (σ : Equiv.Perm S) : Commute (F.Nsym t a sites) (F.permAt S σ) := by
  symm
  show F.permAt S σ * F.Nsym t a sites = F.Nsym t a sites * F.permAt S σ
  rw [Nsym_def, Matrix.mul_sum, Matrix.sum_mul]
  set σ' : Equiv.Perm ι := Equiv.Perm.ofSubtype σ
  have hmem_iff : ∀ T : Finset ι, T ∈ sites.powersetCard a ↔
      T.map σ'.toEmbedding ∈ sites.powersetCard a := by
    intro T
    simp only [Finset.mem_powersetCard, Finset.card_map, and_congr_left_iff]
    intro _
    constructor
    · intro hT x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      by_cases hyS : y ∈ S
      · rw [Equiv.toEmbedding_apply, Equiv.Perm.ofSubtype_apply_of_mem σ hyS]
        exact hS (σ ⟨y, hyS⟩).2
      · rw [Equiv.toEmbedding_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ hyS]
        exact hT hy
    · intro hT y hy
      have hmy : σ' y ∈ sites := hT (Finset.mem_map_of_mem σ'.toEmbedding hy)
      by_cases hyS : y ∈ S
      · exact hS hyS
      · rwa [Equiv.Perm.ofSubtype_apply_of_not_mem σ hyS] at hmy
  refine Finset.sum_nbij' (fun T => T.map σ'.toEmbedding) (fun T => T.map σ'⁻¹.toEmbedding)
    (fun T hT => (hmem_iff T).mp hT)
    (fun T' hT' => by
      have heq : (T'.map σ'⁻¹.toEmbedding).map σ'.toEmbedding = T' := by
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨σ'⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
      exact (hmem_iff _).mpr (by rwa [heq]))
    (fun T _ => by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨σ' x, ⟨x, hx, rfl⟩, by simp⟩)
    (fun T' _ => by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨σ'⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩)
    (fun T _ => F.permAt_mul_symProjAt t S σ T)

/-- `N_a(sites)` commutes with the (anti)symmetrizer of any subset of the sites (any twist). -/
theorem Nsym_commute_symProjAt (t t' : Bool) (a : ℕ) {S sites : Finset ι} (hS : S ⊆ sites) :
    Commute (F.Nsym t a sites) (F.symProjAt t' S) := by
  rw [symProjAt_eq_sum]
  exact (Commute.sum_right _ _ _ fun σ _ =>
    (F.Nsym_commute_perm t a hS σ).smul_right (twist t' σ)).smul_right _

/-- `[L6c]`: the sums on nested or disjoint site sets commute (any twists and sizes). -/
theorem Nsym_commute_nested (t t' : Bool) (a a' : ℕ) {S₁ S₂ : Finset ι}
    (h : S₁ ⊆ S₂ ∨ Disjoint S₁ S₂) : Commute (F.Nsym t a S₁) (F.Nsym t' a' S₂) := by
  rw [F.Nsym_def t a S₁]
  rcases h with h | h
  · exact Commute.sum_left _ _ _ fun T hT =>
      (F.Nsym_commute_symProjAt t' t a' ((Finset.mem_powersetCard.mp hT).1.trans h)).symm
  · rw [F.Nsym_def t' a' S₂]
    exact Commute.sum_left _ _ _ fun T hT => Commute.sum_right _ _ _ fun T' hT' =>
      F.commute_symProjAt_of_disjoint t t'
        (Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hT).1
          (Finset.disjoint_of_subset_right (Finset.mem_powersetCard.mp hT').1 h))

/-- Operators on a field independent of all the sites commute with `N_a(sites)`. -/
theorem commute_op_Nsym {W : Type*} [Fintype W] {ℓ : TC.Lens Ω W} (hℓ : ℓ.Lawful)
    {sites : Finset ι} (h : ∀ i ∈ sites, (F.lens i).Indep ℓ) (A : Matrix W W ℂ) (t : Bool)
    (a : ℕ) : Commute (ℓ.op A) (F.Nsym t a sites) := by
  rw [Nsym_def]
  exact Commute.sum_right _ _ _ fun T hT =>
    F.commute_op_symProjAt hℓ (fun i hi => h i ((Finset.mem_powersetCard.mp hT).1 hi)) A t

/-- `[L6a]` (plan proof): every nonzero eigenvalue of `N_a` is at least `1`. -/
theorem Nsym_spectrum (t : Bool) (a : ℕ) (sites : Finset ι) :
    ∀ x ∈ spectrum ℝ (F.Nsym t a sites), x = 0 ∨ 1 ≤ x := by
  intro x hx
  have hN := F.Nsym_isHermitian t a sites
  rw [hN.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  set μ : ℝ := hN.eigenvalues i
  by_cases hμ : μ = 0
  · exact Or.inl hμ
  · right
    let w : Ω → ℂ := WithLp.ofLp (hN.eigenvectorBasis i)
    have hw_eig : F.Nsym t a sites *ᵥ w = (μ : ℂ) • w := by
      have h := hN.mulVec_eigenvectorBasis i
      exact h
    have hw_ne : w ≠ 0 := by
      intro hz
      have hnorm : ‖hN.eigenvectorBasis i‖ = 1 := hN.eigenvectorBasis.orthonormal.1 i
      have hw0 : hN.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hz
      rw [hw0, norm_zero] at hnorm
      norm_num at hnorm
    have hex : ∃ T ∈ sites.powersetCard a, F.symProjAt t T *ᵥ w ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : F.Nsym t a sites *ᵥ w = 0 := by
        rw [Nsym_def, Matrix.sum_mulVec]
        exact Finset.sum_eq_zero hall
      rw [hz] at hw_eig
      have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      exact hw_ne ((smul_eq_zero.mp hw_eig.symm).resolve_left hμc)
    obtain ⟨T, hT, hu_ne⟩ := hex
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    set u : Ω → ℂ := F.symProjAt t T *ᵥ w
    have hPu : F.symProjAt t T *ᵥ u = u := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, F.symProjAt_mul_self t T]
    have hNu : F.Nsym t a sites *ᵥ u = (μ : ℂ) • u := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, (F.Nsym_commute_symProjAt t t a hTsub).eq,
        ← Matrix.mulVec_mulVec, hw_eig, Matrix.mulVec_smul]
    have hle : F.symProjAt t T ≤ F.Nsym t a sites := by
      rw [← hTcard]; exact F.symProjAt_le_Nsym t hTsub
    have hpsd : (F.Nsym t a sites - F.symProjAt t T).PosSemidef := Matrix.le_iff.mp hle
    have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg u)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hNu, hPu, dotProduct_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have hpos : 0 < (star u ⬝ᵥ u).re := by
      have hsum : (star u ⬝ᵥ u).re = ∑ ω : Ω, Complex.normSq (u ω) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul']
        exact Finset.sum_congr rfl fun ω _ => by
          rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsum]
      obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, u ω₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hu_ne (funext h)
      exact Finset.sum_pos' (fun ω _ => Complex.normSq_nonneg _)
        ⟨ω₀, Finset.mem_univ ω₀, Complex.normSq_pos.mpr hω₀⟩
    nlinarith

/-- **`[L6a]`** `I - P_{ker N_a} ⪯ N_a`: the sum of the `a`-site (anti)symmetrizers dominates the
projection onto the complement of the sector of first row (column) `< a`. -/
theorem one_sub_kerProj_le (t : Bool) (a : ℕ) (sites : Finset ι) :
    1 - nullProj (F.Nsym t a sites) ≤ F.Nsym t a sites :=
  one_sub_nullProj_le_of_spectrum (F.Nsym_isHermitian t a sites) (F.Nsym_spectrum t a sites)

/-- `[L6a]` in sector form: `I - P_{𝒢_a} ⪯ N_{a+1}`. -/
theorem one_sub_sectorProj_le (t : Bool) (a : ℕ) (sites : Finset ι) :
    1 - F.sectorProj t a sites ≤ F.Nsym t (a + 1) sites :=
  F.one_sub_kerProj_le t (a + 1) sites

/-! ### Sectors -/

theorem mem_sector_iff (t : Bool) (a : ℕ) (sites : Finset ι) (ψ : EuclideanSpace ℂ Ω) :
    ψ ∈ F.sector t a sites ↔ F.Nsym t (a + 1) sites *ᵥ WithLp.ofLp ψ = 0 := by
  rw [sector, LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.toLp_eq_zero]

/-- A vector is killed by `N_a` iff it is killed by every summand. -/
theorem Nsym_mulVec_eq_zero_iff (t : Bool) (a : ℕ) (sites : Finset ι) (v : Ω → ℂ) :
    F.Nsym t a sites *ᵥ v = 0 ↔ ∀ T ∈ sites.powersetCard a, F.symProjAt t T *ᵥ v = 0 := by
  constructor
  · intro hv
    have h0 : (star v ⬝ᵥ (F.Nsym t a sites *ᵥ v)).re = 0 := by simp [hv]
    rw [Nsym_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h0
    have hterm : ∀ T : Finset ι,
        (star v ⬝ᵥ (F.symProjAt t T *ᵥ v)).re =
          ∑ ω : Ω, Complex.normSq ((F.symProjAt t T *ᵥ v) ω) := by
      intro T
      have hsq : star v ⬝ᵥ (F.symProjAt t T *ᵥ v) =
          star (F.symProjAt t T *ᵥ v) ⬝ᵥ (F.symProjAt t T *ᵥ v) := by
        calc star v ⬝ᵥ (F.symProjAt t T *ᵥ v)
            = star v ⬝ᵥ (((F.symProjAt t T)ᴴ * F.symProjAt t T) *ᵥ v) := by
              rw [(F.symProjAt_isHermitian t T).eq, F.symProjAt_mul_self t T]
          _ = star v ⬝ᵥ ((F.symProjAt t T)ᴴ *ᵥ (F.symProjAt t T *ᵥ v)) := by
              rw [Matrix.mulVec_mulVec]
          _ = (star v ᵥ* (F.symProjAt t T)ᴴ) ⬝ᵥ (F.symProjAt t T *ᵥ v) := by
              rw [Matrix.dotProduct_mulVec]
          _ = star (F.symProjAt t T *ᵥ v) ⬝ᵥ (F.symProjAt t T *ᵥ v) := by
              rw [Matrix.star_mulVec]
      rw [hsq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
      exact Finset.sum_congr rfl fun ω _ => by
        rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
      Finset.sum_nonneg fun ω _ => Complex.normSq_nonneg _).mp h0
    intro T hT
    have hω := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => Complex.normSq_nonneg _).mp (hall T hT)
    funext ω
    exact Complex.normSq_eq_zero.mp (hω ω (Finset.mem_univ ω))
  · intro h
    rw [Nsym_def, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero h

/-- `ψ ∈ 𝒢_a(sites)` iff every `(a + 1)`-site (anti)symmetrizer of the sites kills `ψ`. -/
theorem mem_sector_iff_forall (t : Bool) (a : ℕ) (sites : Finset ι) (ψ : EuclideanSpace ℂ Ω) :
    ψ ∈ F.sector t a sites ↔
      ∀ T ⊆ sites, T.card = a + 1 → F.symProjAt t T *ᵥ WithLp.ofLp ψ = 0 := by
  rw [mem_sector_iff, Nsym_mulVec_eq_zero_iff]
  simp only [Finset.mem_powersetCard, and_imp]

/-- Relabelling the sites does not change the sums. -/
theorem comap_Nsym {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (t : Bool) (a : ℕ) (S : Finset κ) :
    (F.comap e).Nsym t a S = F.Nsym t a (S.map e) := by
  rw [Nsym_def, Nsym_def, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun T _ => F.comap_symProjAt e t T

/-- Relabelling the sites does not change the sectors. -/
theorem comap_sector {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (t : Bool) (a : ℕ) (S : Finset κ) :
    (F.comap e).sector t a S = F.sector t a (S.map e) := by
  simp only [sector, comap_Nsym]

theorem sector_eq_top_of_card_le (t : Bool) {a : ℕ} {sites : Finset ι} (h : sites.card ≤ a) :
    F.sector t a sites = ⊤ := by
  rw [sector, F.Nsym_eq_zero_of_card_lt t (Nat.lt_succ_of_le h), map_zero, LinearMap.ker_zero]

/-- **`[L6b]`, general form.** Let `X : Ω → Ω'` intertwine the `(a + 1)`-site
(anti)symmetrizers of the sites common to `sites` (on `Ω`) and `sites'` (on `Ω'`). If at most `c`
sites of `sites'` are new, `X` maps `𝒢_a(sites)` into `𝒢_{a+c}(sites')`. -/
theorem mapsTo_sector {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (F' : SiteFamily Ω' ι V)
    {t : Bool} {a c : ℕ} {sites sites' : Finset ι} (hc : (sites' \ sites).card ≤ c)
    {X : Matrix Ω' Ω ℂ}
    (hX : ∀ T ⊆ sites ∩ sites', T.card = a + 1 → F'.symProjAt t T * X = X * F.symProjAt t T) :
    Set.MapsTo (Matrix.toEuclideanLin X) (F.sector t a sites) (F'.sector t (a + c) sites') := by
  intro ψ hψ
  rw [SetLike.mem_coe, F'.mem_sector_iff_forall]
  intro T' hT'sub hT'card
  have hsplit : (T' \ sites).card + (T' ∩ sites).card = T'.card :=
    Finset.card_sdiff_add_card_inter T' sites
  have hdiff : (T' \ sites).card ≤ c :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff hT'sub (Finset.Subset.refl sites))).trans hc
  have hcard_inter : a + 1 ≤ (T' ∩ sites).card := by omega
  obtain ⟨T, hTsub_inter, hTcard⟩ := Finset.exists_subset_card_eq hcard_inter
  have hT_T' : T ⊆ T' := hTsub_inter.trans Finset.inter_subset_left
  have hT_sites : T ⊆ sites := hTsub_inter.trans Finset.inter_subset_right
  have hT_both : T ⊆ sites ∩ sites' := Finset.subset_inter hT_sites (hT_T'.trans hT'sub)
  have hkill : F.symProjAt t T *ᵥ WithLp.ofLp ψ = 0 :=
    (F.mem_sector_iff_forall t a sites ψ).mp (SetLike.mem_coe.mp hψ) T hT_sites hTcard
  calc F'.symProjAt t T' *ᵥ WithLp.ofLp (Matrix.toEuclideanLin X ψ)
      = (F'.symProjAt t T' * X) *ᵥ WithLp.ofLp ψ := by
        rw [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ = ((F'.symProjAt t T' * F'.symProjAt t T) * X) *ᵥ WithLp.ofLp ψ := by
        rw [F'.symProjAt_mul_symProjAt_of_subset t hT_T']
    _ = (F'.symProjAt t T' * (F'.symProjAt t T * X)) *ᵥ WithLp.ofLp ψ := by
        rw [Matrix.mul_assoc]
    _ = (F'.symProjAt t T' * (X * F.symProjAt t T)) *ᵥ WithLp.ofLp ψ := by
        rw [hX T hT_both hTcard]
    _ = (F'.symProjAt t T' * X) *ᵥ (F.symProjAt t T *ᵥ WithLp.ofLp ψ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hkill, Matrix.mulVec_zero]

/-- The sectors grow with the bound and shrink with the sites. -/
theorem sector_mono (t : Bool) {a b : ℕ} {sites sites' : Finset ι} (hab : a ≤ b)
    (hs : sites' ⊆ sites) : F.sector t a sites ≤ F.sector t b sites' := by
  intro ψ hψ
  have hc : (sites' \ sites).card ≤ b - a := by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]
    exact Nat.zero_le _
  have hm := F.mapsTo_sector F (t := t) (a := a) (c := b - a) hc (X := 1)
    (fun T _ _ => by simp) hψ
  rw [Nat.add_sub_of_le hab] at hm
  simpa [Matrix.toLpLin_apply] using hm

/-- **`[L6b]`, insertion.** A map inserting one new site `x` (and intertwining the
(anti)symmetrizers of the old sites) maps `𝒢_a(old)` into `𝒢_{a+1}(old ∪ {x})`. -/
theorem insert_mapsTo_sector {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (F' : SiteFamily Ω' ι V)
    {t : Bool} {a : ℕ} {sites : Finset ι} (x : ι) {X : Matrix Ω' Ω ℂ}
    (hX : ∀ T ⊆ sites, T.card = a + 1 → F'.symProjAt t T * X = X * F.symProjAt t T) :
    Set.MapsTo (Matrix.toEuclideanLin X) (F.sector t a sites)
      (F'.sector t (a + 1) (insert x sites)) := by
  have hsub : insert x sites \ sites ⊆ {x} := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert] at hy
    rw [Finset.mem_singleton]
    exact hy.1.resolve_right hy.2
  exact F.mapsTo_sector F' ((Finset.card_le_card hsub).trans (Finset.card_singleton x).le)
    fun T hT hTc => hX T (hT.trans Finset.inter_subset_left) hTc

/-- **`[L6b]`, contraction.** A map onto a subset of the sites (for example `V_i†`, onto the
remaining sites `[k] ∖ {i}`) intertwining their (anti)symmetrizers maps `𝒢_a(sites)` into
`𝒢_a(sites')`. -/
theorem contract_mapsTo_sector {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    (F' : SiteFamily Ω' ι V) {t : Bool} {a : ℕ} {sites sites' : Finset ι} (hs : sites' ⊆ sites)
    {X : Matrix Ω' Ω ℂ}
    (hX : ∀ T ⊆ sites', T.card = a + 1 → F'.symProjAt t T * X = X * F.symProjAt t T) :
    Set.MapsTo (Matrix.toEuclideanLin X) (F.sector t a sites) (F'.sector t a sites') := by
  have h0 : (sites' \ sites).card ≤ 0 := by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]
  exact F.mapsTo_sector F' (c := 0) h0 fun T hT hTc => hX T (hT.trans Finset.inter_subset_right) hTc

/-! ### Sector projections -/

theorem sectorProj_isHermitian (t : Bool) (a : ℕ) (sites : Finset ι) :
    (F.sectorProj t a sites).IsHermitian :=
  nullProj_isHermitian _

theorem sectorProj_mul_self (t : Bool) (a : ℕ) (sites : Finset ι) :
    F.sectorProj t a sites * F.sectorProj t a sites = F.sectorProj t a sites :=
  nullProj_mul_self _

theorem sectorProj_posSemidef (t : Bool) (a : ℕ) (sites : Finset ι) :
    (F.sectorProj t a sites).PosSemidef :=
  nullProj_posSemidef _

theorem Nsym_mul_sectorProj (t : Bool) (a : ℕ) (sites : Finset ι) :
    F.Nsym t (a + 1) sites * F.sectorProj t a sites = 0 :=
  mul_nullProj _

/-- `ψ ∈ 𝒢_a` iff `P_{𝒢_a} ψ = ψ`. -/
theorem mem_sector_iff_sectorProj (t : Bool) (a : ℕ) (sites : Finset ι) (ψ : EuclideanSpace ℂ Ω) :
    ψ ∈ F.sector t a sites ↔ F.sectorProj t a sites *ᵥ WithLp.ofLp ψ = WithLp.ofLp ψ := by
  rw [mem_sector_iff, sectorProj, nullProj_mulVec_eq_self_iff (F.Nsym_isHermitian t (a + 1) sites)]

/-- The sector is the range of the sector projection. -/
theorem range_sectorProj (t : Bool) (a : ℕ) (sites : Finset ι) :
    LinearMap.range (Matrix.toEuclideanLin (F.sectorProj t a sites)) = F.sector t a sites := by
  ext ψ
  constructor
  · rintro ⟨φ, rfl⟩
    rw [F.mem_sector_iff_sectorProj, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      F.sectorProj_mul_self]
  · intro hψ
    refine ⟨ψ, ?_⟩
    rw [Matrix.toLpLin_apply, (F.mem_sector_iff_sectorProj t a sites ψ).mp hψ]

/-- **`[L6c]`** The kernel projections of `N_a(S₁)` and `N_{a'}(S₂)` commute for nested or
disjoint `S₁, S₂` (any twists and sizes). -/
theorem kerProj_commute_nested (t t' : Bool) (a a' : ℕ) {S₁ S₂ : Finset ι}
    (h : S₁ ⊆ S₂ ∨ Disjoint S₁ S₂) :
    Commute (nullProj (F.Nsym t a S₁)) (nullProj (F.Nsym t' a' S₂)) :=
  nullProj_commute_nullProj (F.Nsym_commute_nested t t' a a' h)

/-- `[L6c]` in sector form: the projections onto `𝒢_a(S₁)` and `𝒢_{a'}(S₂)` commute. -/
theorem sectorProj_commute_nested (t t' : Bool) (a a' : ℕ) {S₁ S₂ : Finset ι}
    (h : S₁ ⊆ S₂ ∨ Disjoint S₁ S₂) :
    Commute (F.sectorProj t a S₁) (F.sectorProj t' a' S₂) :=
  F.kerProj_commute_nested t t' (a + 1) (a' + 1) h

/-- The sector projection commutes with the permutations of any subset of the sites. -/
theorem sectorProj_commute_perm (t : Bool) (a : ℕ) {S sites : Finset ι} (hS : S ⊆ sites)
    (σ : Equiv.Perm S) : Commute (F.sectorProj t a sites) (F.permAt S σ) :=
  nullProj_commute (F.Nsym_commute_perm t (a + 1) hS σ)

/-- The sector projection commutes with the (anti)symmetrizers of the subsets of the sites. -/
theorem sectorProj_commute_symProjAt (t t' : Bool) (a : ℕ) {S sites : Finset ι}
    (hS : S ⊆ sites) : Commute (F.sectorProj t a sites) (F.symProjAt t' S) :=
  nullProj_commute (F.Nsym_commute_symProjAt t t' (a + 1) hS)

/-- Operators on a field independent of all the sites commute with the sector projection. -/
theorem commute_op_sectorProj {W : Type*} [Fintype W] {ℓ : TC.Lens Ω W} (hℓ : ℓ.Lawful)
    {sites : Finset ι} (h : ∀ i ∈ sites, (F.lens i).Indep ℓ) (A : Matrix W W ℂ) (t : Bool)
    (a : ℕ) : Commute (ℓ.op A) (F.sectorProj t a sites) :=
  (nullProj_commute (F.commute_op_Nsym hℓ h A t (a + 1)).symm).symm

end SiteFamily

end

end Indefinite.LApp
