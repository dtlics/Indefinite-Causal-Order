import Indefinite.TCRegisterOps
import QIT.Symmetry.SymmetricSubspace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Finset.Powerset

/-!
# Symmetrizers on sites, part A: site families and local (anti)symmetrizers

First part of the Tier C module `LAppSymSectors` (row `LAppSymSectors` of Tier C outline,
Part 5.6). Consumers import `Indefinite.LAppSymSectors`, which imports this file and defines the
sums `N_a`, the sectors `𝒢_a = ker N_{a+1}` and their projections (`[L6a]`–`[L6c]`).

**Paper.** Appendix C (`locations.tex`), subsection `app:port`: the sectors of `eq:portbound`
("first row at most `a`", "first column at most `a'`"), the domination of the sector projection
by the sum of the `a`-site symmetrizers (antisymmetrizers for the columns) behind `eq:rows`, and
the joint `(I_i, O_i)` list of `eq:jointrow`. "Sites with the wrong tag contribute zero": a site
can be absent from a configuration, and then every operator on it vanishes there.

**Plan.** lower-bound appendix outline: Def B.5 (`N_a = ∑_{|S| = a} Π^{sym}_S ⊗ I`, `𝒢_a = ker N_{a+1}`,
`𝒢'_{a'}` with antisymmetrizers), `[L6]` companions (a)–(c) with their proofs, §5.1 entry
`LAppSymSectors`, and the uses in `[L8]` (trace of `Π^{sym}_a`, QIT `symmetricProjectionMatrix`),
`[L9]` (joint list) and `[L15]`.

## Content of this part

* `SiteFamily Ω ι V`: lawful, pairwise independent partial data fields (`TC.Lens`) of type `V`
  on the configurations `Ω`, indexed by the sites `ι`. Constructors: `ofRegs` (the addresses of a
  register layout `TC.Regs`), `tensor` (the factors of `ι → V`), `comap` (relabel along an
  embedding), `pair` (two families sitewise) and `joint` (the joint slots `(I_s, O_s)`).
* `lensOn S`: the joint field of the sites of a `Finset S` (present where all of them are), with
  `lensOn_lawful`, `lensOn_indep_of`, `lensOn_indep` (disjoint site sets).
* Local matrices on words `κ → V`: `wordMat σ` (entry `(x, y)` is `[x ∘ σ = y]`, the convention of
  `PBT.siteMatrix`), the sign `twist t σ`, and the symmetrizer (`t = false`) or antisymmetrizer
  (`t = true`) `symMat t = (|κ|!)⁻¹ ∑_σ twist t σ • wordMat σ`: a Hermitian idempotent
  (`symMat_isHermitian`, `symMat_mul_self`, `symMat_posSemidef`) absorbing the permutations
  (`wordMat_mul_symMat`, `symMat_mul_wordMat`), with traces `C(|κ| + |V| - 1, |κ|)`
  (`trace_symMat_false`) and `C(|V|, |κ|)` (`trace_symMat_true`), and equal to QIT's
  `symmetricProjectionMatrix` for `κ = Fin n` (`symMat_false_submatrix_tensorPowerEquiv`).
* Operators on `Ω`: `permAt S σ` and `symProjAt t S` (the plan's `symProjAt S` is
  `symProjAt false S`): `symMat` and `wordMat` carried by `lensOn S`. Algebra:
  `symProjAt_eq_sum`, `permAt_mul`, `permAt_conjTranspose`, `symProjAt_isHermitian`,
  `symProjAt_mul_self`, `symProjAt_posSemidef`, absorption `symProjAt_mul_symProjAt_of_subset`
  (`Π_T Π_S = Π_S Π_T = Π_T` for `S ⊆ T`), conjugation `permAt_mul_symProjAt`
  (`P_σ Π_T = Π_{σ(T)} P_σ`), `commute_symProjAt_of_disjoint`, `commute_op_symProjAt`.
* Bridges: `tensor_permAt`, `tensor_symProjAt`, `tensor_symProjAt_univ` (the tensor sites are the
  usual `Π^{sym}_S ⊗ I`), `comap_symProjAt`, `ofRegs_permAt_swap` (the register swap `swapAt`).

## Conventions

* Zero convention (as in `TC.Lens.op`): `permAt S σ` and `symProjAt t S` vanish on the
  configurations where some site of `S` is absent. In particular `symProjAt t ∅ = 1`
  (`symProjAt_empty`) and `permAt S 1` is the projection onto "all sites of `S` present".
* `t = false`: symmetrizers ("first row"); `t = true`: antisymmetrizers ("first column").
* `wordMat σ` moves the letter at position `i` to position `σ i`: `wordMat σ *ᵥ v = v ∘ (· ∘ σ)`;
  it is multiplicative, `wordMat (σ * τ) = wordMat σ * wordMat τ`.

## Proof routes

* `lensOn_lawful`, `lensOn_indep_of`: induction on the list `S.attach.toList` (`List.Nodup`);
  writes on distinct independent lawful fields commute (`Indep.set_comm`) and preserve the other
  fields (`get_left_set_right`, `get_right_set_left`), the last write wins (`set_set`).
  Presence (`isSome`) of every site is invariant under all writes.
* `wordMat_*`: `Matrix.permMatrix_mul` (which reverses the order) and
  `wordEquiv (σ * τ) = wordEquiv τ * wordEquiv σ`; `Matrix.conjTranspose_permMatrix`.
* `wordMat_mul_symMat`: reindex the sum by `τ ↦ σ * τ` (`Equiv.mulLeft`), `twist_mul`, `twist_inv`.
  `symMat_mul_self`: expand and use `wordMat_mul_symMat`, `twist_mul_self`, `card_perm`.
* `trace_symMat_false`: `symMat_false_submatrix_tensorPowerEquiv` (relabel `Fin n ≃ κ`,
  `Fintype.equivFin`, `Matrix.trace_submatrix`), QIT `symmetricProjectionMatrix_trace_eq_profile_card`,
  `tensorPowerProfile_card_eq_choose` (`V` nonempty; `V` empty: both sides are `[κ empty]`).
  `trace_symMat_true`: `trace (wordMat σ) = #{x | x ∘ σ = x} = |V| ^ #cycles` and
  `∑_σ sign σ |V|^{#cycles σ} = |V| (|V| - 1) ⋯ (|V| - |κ| + 1)`; or an explicit basis of
  antisymmetric vectors indexed by the `|κ|`-subsets of `V` (after fixing `κ ≃ Fin |κ|`).
* `symProjAt_mul_symProjAt_of_subset`: on configurations where `T` is present, `lensOn T` splits
  into `lensOn S` and `lensOn (T \ S)` (`TC.Lens.op_pair_kronecker`); `Π_T (Π_S ⊗ I) = Π_T` is
  `symMat_mul_wordMat` summed over the permutations of `T` fixing `T \ S` (`Equiv.Perm.ofSubtype`).
  Where `T` is absent both sides vanish (`op_mul_apply_of_get_eq_none`).
* `permAt_mul_symProjAt`: entrywise; on configurations where `S ∪ T` is present both sides are
  `[ω' is ω with the sites of S ∪ T rewritten]` times the tensor-product identity
  `P_σ Π_T P_σ⁻¹ = Π_{σ(T)}` (conjugation `ofSubtype σ * π * (ofSubtype σ)⁻¹` maps the
  permutations of `T` onto those of `σ(T)`, preserving signs); where `S ∪ T` is absent both
  sides vanish.
* `tensor_permAt`: entrywise, `Lens.op_apply`, `link_of_get`; `writeOn` on the coordinates of `S`
  is `Function.update` on these coordinates.
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder

noncomputable section

/-- A **site family**: for every site `i : ι` a lawful partial data field of type `V` on the
configurations `Ω`, distinct sites being independent (as the addresses of a register layout
`TC.Regs`). A site may be absent from a configuration (a blank slot, a wrong tag); operators on
absent sites vanish (zero convention of `TC.Lens.op`). -/
structure SiteFamily (Ω ι V : Type*) where
  /-- The data field of each site. -/
  lens : ι → TC.Lens Ω V
  /-- Every site is a lawful field. -/
  lawful : ∀ i, (lens i).Lawful
  /-- Distinct sites are independent fields. -/
  indep : ∀ i j, i ≠ j → (lens i).Indep (lens j)

namespace SiteFamily

variable {Ω ι κ V W : Type*}

/-! ### Constructors -/

/-- The sites of a register layout: its addresses (`out`, `ref`, `slotIn s`, `slotOut s`). -/
def ofRegs {L k : ℕ} (ℛ : TC.Regs Ω L k) : SiteFamily Ω (TC.Addr L) (TC.Dat k) where
  lens := ℛ.lens
  lawful := ℛ.lawful
  indep := ℛ.indep

/-- Relabel (and restrict) a site family along an embedding `e : κ ↪ ι`. -/
def comap (F : SiteFamily Ω ι V) (e : κ ↪ ι) : SiteFamily Ω κ V where
  lens j := F.lens (e j)
  lawful j := F.lawful (e j)
  indep i j hij := F.indep (e i) (e j) (e.injective.ne hij)

/-- Two site families on the same configurations, paired sitewise: site `i` carries the pair of
the two fields of `i` (present where both are). The two families must be independent. -/
def pair (F : SiteFamily Ω ι V) (G : SiteFamily Ω ι W)
    (hFG : ∀ i j, (F.lens i).Indep (G.lens j)) : SiteFamily Ω ι (V × W) where
  lens i := (F.lens i).pair (G.lens i)
  lawful i := (F.lawful i).pair (G.lawful i) (hFG i i)
  indep i j hij :=
    ((F.indep i j hij).pair_right (hFG i j)).pair_left
      ((hFG j i).symm.pair_right (G.indep i j hij))

/-- The tensor-product sites: the configurations are the words `ι → V` and site `i` is the
coordinate `i` (always present). -/
def tensor (ι V : Type*) [DecidableEq ι] : SiteFamily (ι → V) ι V where
  lens i := TC.Lens.pi i TC.Lens.whole
  lawful i := TC.Lens.Lawful.whole.pi i
  indep _ _ hij := TC.Lens.indep_pi_of_ne hij _ _

/-- The joint slots of a register layout: site `s : Fin L` carries the pair `(I_s, O_s)` of the
input and fresh registers of slot `s` (the joint list of `eq:jointrow`, center of dimension
`N = 4^k`). -/
def joint {L k : ℕ} (ℛ : TC.Regs Ω L k) : SiteFamily Ω (Fin L) (TC.Dat k × TC.Dat k) :=
  ((ofRegs ℛ).comap ⟨TC.Addr.slotIn, fun _ _ h => TC.Addr.slotIn.inj h⟩).pair
    ((ofRegs ℛ).comap ⟨TC.Addr.slotOut, fun _ _ h => TC.Addr.slotOut.inj h⟩)
    fun i j => ℛ.indep (TC.Addr.slotIn i) (TC.Addr.slotOut j) (fun h => by cases h)

@[simp] theorem ofRegs_lens {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    (ofRegs ℛ).lens a = ℛ.lens a := rfl

@[simp] theorem comap_lens (F : SiteFamily Ω ι V) (e : κ ↪ ι) (j : κ) :
    (F.comap e).lens j = F.lens (e j) := rfl

@[simp] theorem pair_lens (F : SiteFamily Ω ι V) (G : SiteFamily Ω ι W)
    (hFG : ∀ i j, (F.lens i).Indep (G.lens j)) (i : ι) :
    (F.pair G hFG).lens i = (F.lens i).pair (G.lens i) := rfl

@[simp] theorem tensor_lens [DecidableEq ι] (i : ι) :
    (tensor ι V).lens i = TC.Lens.pi i TC.Lens.whole := rfl

@[simp] theorem joint_lens {L k : ℕ} (ℛ : TC.Regs Ω L k) (s : Fin L) :
    (joint ℛ).lens s = (ℛ.lens (TC.Addr.slotIn s)).pair (ℛ.lens (TC.Addr.slotOut s)) := rfl

/-! ### The joint field of a set of sites -/

section Lens

variable (F : SiteFamily Ω ι V)

/-- Write the values `g` into the sites of `S`, one site after the other (the order is
irrelevant: the sites are independent). -/
def writeOn (S : Finset ι) (g : S → V) (ω : Ω) : Ω :=
  S.attach.toList.foldr (fun (i : S) ω' => (F.lens i).set ω' (g i)) ω

/-- The joint field of the sites of `S`: present where every site of `S` is present, with value
the family of their values; writing it writes every site of `S`. For `S = ∅` it is present
everywhere and writing does nothing. -/
def lensOn (S : Finset ι) : TC.Lens Ω (S → V) where
  get ω := if h : ∀ i : S, ((F.lens i).get ω).isSome then
      some fun i => ((F.lens i).get ω).get (h i)
    else none
  set ω g := if ∀ i : S, ((F.lens i).get ω).isSome then F.writeOn S g ω else ω

private def foldWrite (l : List (ι × V)) (ω : Ω) : Ω :=
  l.foldr (fun p ω' => (F.lens p.1).set ω' p.2) ω

private theorem foldWrite_nil (ω : Ω) : F.foldWrite [] ω = ω := rfl

private theorem foldWrite_cons (p : ι × V) (t : List (ι × V)) (ω : Ω) :
    F.foldWrite (p :: t) ω = (F.lens p.1).set (F.foldWrite t ω) p.2 := rfl

private theorem writeOn_eq_foldWrite (S : Finset ι) (g : S → V) (ω : Ω) :
    F.writeOn S g ω = F.foldWrite (S.attach.toList.map fun i : S => (i.1, g i)) ω := by
  simp [writeOn, foldWrite, List.foldr_map]

private theorem foldWrite_append (l₁ l₂ : List (ι × V)) (ω : Ω) :
    F.foldWrite (l₁ ++ l₂) ω = F.foldWrite l₁ (F.foldWrite l₂ ω) := by
  simp [foldWrite, List.foldr_append]

private theorem get_foldWrite_of_not_mem (l : List (ι × V)) (ω : Ω)
    {j : ι} (hj : ∀ p ∈ l, p.1 ≠ j) :
    (F.lens j).get (F.foldWrite l ω) = (F.lens j).get ω := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [foldWrite_cons]
    have hne : j ≠ p.1 := (hj p (List.mem_cons_self ..)).symm
    rw [(F.indep j p.1 hne).get_left_set_right]
    exact ih fun q hq => hj q (List.mem_cons_of_mem _ hq)

private theorem get_foldWrite_of_mem (l : List (ι × V)) (ω : Ω)
    (hnd : (l.map Prod.fst).Nodup) {i : ι} {v : V} (hi : (i, v) ∈ l) :
    (F.lens i).get (F.foldWrite l ω) = ((F.lens i).get ω).map fun _ => v := by
  induction l with
  | nil => cases hi
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [foldWrite_cons]
    rcases List.mem_cons.mp hi with hp | hmem
    · rw [← hp, (F.lawful i).get_set, F.get_foldWrite_of_not_mem t ω]
      intro q hq hqi
      have hm : q.1 ∈ t.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hq
      rw [hqi] at hm
      rw [← hp] at hnd
      exact hnd.1 hm
    · have hne : i ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
      rw [(F.indep i p.1 hne).get_left_set_right]
      exact ih hnd.2 hmem

private theorem isSome_get_foldWrite (l : List (ι × V)) (ω : Ω) (j : ι) :
    ((F.lens j).get (F.foldWrite l ω)).isSome = ((F.lens j).get ω).isSome := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [foldWrite_cons]
    by_cases h : j = p.1
    · rw [← h, (F.lawful j).get_set, Option.isSome_map, ih]
    · rw [(F.indep j p.1 h).get_left_set_right, ih]

private theorem get_foldWrite_indep {ℓ : TC.Lens Ω W}
    (l : List (ι × V)) (ω : Ω) (h : ∀ p ∈ l, (F.lens p.1).Indep ℓ) :
    ℓ.get (F.foldWrite l ω) = ℓ.get ω := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [foldWrite_cons, (h p (List.mem_cons_self ..)).get_right_set_left]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem set_foldWrite_comm {ℓ : TC.Lens Ω W}
    (l : List (ι × V)) (ω : Ω) (w : W) (h : ∀ p ∈ l, (F.lens p.1).Indep ℓ) :
    ℓ.set (F.foldWrite l ω) w = F.foldWrite l (ℓ.set ω w) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [foldWrite_cons, foldWrite_cons, ← (h p (List.mem_cons_self ..)).set_comm,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

private theorem foldWrite_eq_self (l : List (ι × V)) (ω : Ω)
    (h : ∀ p ∈ l, (F.lens p.1).get ω = some p.2) :
    F.foldWrite l ω = ω := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [foldWrite_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq),
      (F.lawful p.1).set_get ω p.2 (h p (List.mem_cons_self ..))]

private theorem foldWrite_set_of_mem (l : List (ι × V)) (ω : Ω)
    (hnd : (l.map Prod.fst).Nodup) {i : ι} {v w : V} (hi : (i, v) ∈ l) :
    F.foldWrite l ((F.lens i).set ω w) = F.foldWrite l ω := by
  induction l with
  | nil => cases hi
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [foldWrite_cons, foldWrite_cons]
    rcases List.mem_cons.mp hi with hp | hmem
    · rw [← hp]
      have hcomm : ∀ q ∈ t, (F.lens q.1).Indep (F.lens i) := fun q hq =>
        F.indep q.1 i fun h => by
          have hm : q.1 ∈ t.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hq
          rw [h] at hm
          rw [← hp] at hnd
          exact hnd.1 hm
      rw [← F.set_foldWrite_comm t ω w hcomm, (F.lawful i).set_set]
    · rw [ih hnd.2 hmem]

private theorem foldWrite_foldWrite_of_subset (l₁ l₂ : List (ι × V)) (ω : Ω)
    (hnd : (l₁.map Prod.fst).Nodup)
    (hsub : ∀ q ∈ l₂, ∃ v, (q.1, v) ∈ l₁) :
    F.foldWrite l₁ (F.foldWrite l₂ ω) = F.foldWrite l₁ ω := by
  induction l₂ with
  | nil => rfl
  | cons q t ih =>
    rw [foldWrite_cons]
    obtain ⟨v, hv⟩ := hsub q (List.mem_cons_self ..)
    rw [F.foldWrite_set_of_mem l₁ _ hnd hv]
    exact ih fun r hr => hsub r (List.mem_cons_of_mem _ hr)

private theorem foldWrite_perm {l₁ l₂ : List (ι × V)}
    (hp : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) (ω : Ω) :
    F.foldWrite l₁ ω = F.foldWrite l₂ ω := by
  induction hp generalizing ω with
  | nil => rfl
  | cons p _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [foldWrite_cons, foldWrite_cons, ih hnd.2 ω]
  | swap q p t =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    rw [foldWrite_cons, foldWrite_cons, foldWrite_cons, foldWrite_cons]
    exact (F.indep p.1 q.1 hnd.1.1).set_comm (F.foldWrite t ω) p.2 q.2
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hnd ω).trans (ih₂ ((hp₁.map Prod.fst).nodup_iff.mp hnd) ω)

private theorem nodup_map_fst_attach (S : Finset ι) (g : S → V) :
    ((S.attach.toList.map fun i : S => (i.1, g i)).map Prod.fst).Nodup := by
  rw [List.map_map]
  have hfn : Prod.fst ∘ (fun i : S => (i.1, g i)) = Subtype.val := rfl
  rw [hfn]
  exact (Finset.nodup_toList S.attach).map Subtype.val_injective

private theorem mem_map_attach_iff (S : Finset ι) (g : S → V) (p : ι × V) :
    p ∈ S.attach.toList.map (fun i : S => (i.1, g i)) ↔ ∃ h : p.1 ∈ S, p.2 = g ⟨p.1, h⟩ := by
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, hp⟩
    cases p with
    | mk p1 p2 =>
      obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      dsimp only at h1 h2 ⊢
      subst h1
      exact ⟨hi, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, h1⟩, Prod.ext rfl h2.symm⟩

private theorem get_writeOn_of_mem (S : Finset ι) (g : S → V) (ω : Ω)
    (i : S) : (F.lens i.1).get (F.writeOn S g ω) = ((F.lens i.1).get ω).map fun _ => g i := by
  rw [F.writeOn_eq_foldWrite]
  refine F.get_foldWrite_of_mem _ ω (nodup_map_fst_attach S g) ?_
  rw [mem_map_attach_iff]
  exact ⟨i.2, rfl⟩

private theorem isSome_get_writeOn (S : Finset ι) (g : S → V) (ω : Ω) (j : ι) :
    ((F.lens j).get (F.writeOn S g ω)).isSome = ((F.lens j).get ω).isSome := by
  rw [F.writeOn_eq_foldWrite]
  exact F.isSome_get_foldWrite _ ω j

private theorem writeOn_eq_foldWrite_of_perm (S : Finset ι) (g : S → V)
    (l : List (ι × V)) (ω : Ω)
    (hp : (S.attach.toList.map fun i : S => (i.1, g i)).Perm l) :
    F.writeOn S g ω = F.foldWrite l ω := by
  rw [F.writeOn_eq_foldWrite]
  exact F.foldWrite_perm hp (nodup_map_fst_attach S g) ω

private theorem writeOn_writeOn [DecidableEq ι] (S T : Finset ι)
    (g : S → V) (h : T → V) (ω : Ω) :
    F.writeOn S g (F.writeOn T h ω) =
      F.writeOn (S ∪ T) (fun i =>
        if hS : i.1 ∈ S then g ⟨i.1, hS⟩
        else h ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hS⟩) ω := by
  let f : (S ∪ T : Finset ι) → V := fun i =>
    if hS : i.1 ∈ S then g ⟨i.1, hS⟩
    else h ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hS⟩
  let lS := S.attach.toList.map fun i : S => (i.1, g i)
  let lT := T.attach.toList.map fun i : T => (i.1, h i)
  let lST := (S ∪ T).attach.toList.map fun i : (S ∪ T : Finset ι) => (i.1, f i)
  let lT' := (T \ S).attach.toList.map fun i : (T \ S : Finset ι) =>
    (i.1, h ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
  have hperm : (lS ++ lT').Perm lST := by
    have hnd1 : (lS ++ lT').Nodup := by
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact (nodup_map_fst_attach S g).of_map Prod.fst
      · exact (nodup_map_fst_attach (T \ S) _).of_map Prod.fst
      · intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨h1, _⟩ := (mem_map_attach_iff S g p).mp hp1
        obtain ⟨h2, _⟩ := (mem_map_attach_iff (T \ S) _ p).mp hp2
        exact (Finset.mem_sdiff.mp h2).2 h1
    have hnd2 : lST.Nodup := (nodup_map_fst_attach (S ∪ T) f).of_map Prod.fst
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => ?_
    rw [List.mem_append, mem_map_attach_iff, mem_map_attach_iff, mem_map_attach_iff]
    constructor
    · rintro (⟨hS, hp2⟩ | ⟨hTS, hp2⟩)
      · exact ⟨Finset.mem_union_left T hS, by rw [hp2]; simp [f, hS]⟩
      · obtain ⟨hT, hnS⟩ := Finset.mem_sdiff.mp hTS
        exact ⟨Finset.mem_union_right S hT, by rw [hp2]; simp [f, hnS]⟩
    · rintro ⟨hU, hp2⟩
      by_cases hS : p.1 ∈ S
      · left; exact ⟨hS, by rw [hp2]; simp [f, hS]⟩
      · right
        have hT := (Finset.mem_union.mp hU).resolve_left hS
        exact ⟨Finset.mem_sdiff.mpr ⟨hT, hS⟩, by rw [hp2]; simp [f, hS]⟩
  have hsplit : F.foldWrite lT ω = F.foldWrite (lT' ++ (T ∩ S).attach.toList.map
      fun i : (T ∩ S : Finset ι) => (i.1, h ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)) ω := by
    refine F.foldWrite_perm ?_ (nodup_map_fst_attach T h) ω
    let lTI := (T ∩ S).attach.toList.map
      fun i : (T ∩ S : Finset ι) => (i.1, h ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
    have hnd2 : (lT' ++ lTI).Nodup := by
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact (nodup_map_fst_attach (T \ S) _).of_map Prod.fst
      · exact (nodup_map_fst_attach (T ∩ S) _).of_map Prod.fst
      · intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨h1, _⟩ := (mem_map_attach_iff (T \ S) _ p).mp hp1
        obtain ⟨h2, _⟩ := (mem_map_attach_iff (T ∩ S) _ p).mp hp2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    refine (List.perm_ext_iff_of_nodup ((nodup_map_fst_attach T h).of_map Prod.fst) hnd2).mpr
      fun p => ?_
    rw [List.mem_append, mem_map_attach_iff, mem_map_attach_iff, mem_map_attach_iff]
    constructor
    · rintro ⟨hT, hp2⟩
      by_cases hS : p.1 ∈ S
      · right; exact ⟨Finset.mem_inter.mpr ⟨hT, hS⟩, hp2⟩
      · left; exact ⟨Finset.mem_sdiff.mpr ⟨hT, hS⟩, hp2⟩
    · rintro (⟨h1, hp2⟩ | ⟨h2, hp2⟩)
      · exact ⟨(Finset.mem_sdiff.mp h1).1, hp2⟩
      · exact ⟨(Finset.mem_inter.mp h2).1, hp2⟩
  rw [F.writeOn_eq_foldWrite, F.writeOn_eq_foldWrite, F.writeOn_eq_foldWrite]
  change F.foldWrite lS (F.foldWrite lT ω) = F.foldWrite lST ω
  rw [hsplit, F.foldWrite_append, ← F.foldWrite_append,
    F.foldWrite_foldWrite_of_subset (lS ++ lT') _ ω ((hperm.map Prod.fst).nodup_iff.mpr
      (nodup_map_fst_attach (S ∪ T) f))]
  · exact F.foldWrite_perm hperm ((hperm.map Prod.fst).nodup_iff.mpr
      (nodup_map_fst_attach (S ∪ T) f)) ω
  · intro q hq
    obtain ⟨hTI, _⟩ := (mem_map_attach_iff (T ∩ S) _ q).mp hq
    have hS : q.1 ∈ S := (Finset.mem_inter.mp hTI).2
    exact ⟨g ⟨q.1, hS⟩, List.mem_append_left _ ((mem_map_attach_iff S g _).mpr ⟨hS, rfl⟩)⟩

theorem lensOn_get_eq_some_iff {S : Finset ι} {ω : Ω} {g : S → V} :
    (F.lensOn S).get ω = some g ↔ ∀ i : S, (F.lens i).get ω = some (g i) := by
  unfold lensOn
  by_cases h : ∀ i : S, ((F.lens i).get ω).isSome
  · simp only [dif_pos h, Option.some.injEq]
    constructor
    · intro hg i
      rw [← hg]
      exact (Option.some_get (h i)).symm
    · intro hg
      funext i
      exact Option.some.inj (by rw [Option.some_get (h i), hg i])
  · simp only [dif_neg h, reduceCtorEq, false_iff]
    intro hg
    apply h
    intro i
    rw [hg i]
    rfl

theorem lensOn_get_eq_none_iff {S : Finset ι} {ω : Ω} :
    (F.lensOn S).get ω = none ↔ ∃ i ∈ S, (F.lens i).get ω = none := by
  unfold lensOn
  by_cases h : ∀ i : S, ((F.lens i).get ω).isSome
  · simp only [dif_pos h, reduceCtorEq, false_iff]
    rintro ⟨i, hi, hnone⟩
    have := h ⟨i, hi⟩
    rw [hnone] at this
    exact Bool.false_ne_true this
  · simp only [dif_neg h, true_iff]
    push Not at h
    obtain ⟨⟨i, hi⟩, hnone⟩ := h
    exact ⟨i, hi, Option.not_isSome_iff_eq_none.mp hnone⟩

/-- The joint field of a set of sites is lawful. -/
theorem lensOn_lawful (S : Finset ι) : (F.lensOn S).Lawful := by
  refine ⟨fun ω g => ?_, fun ω g g' => ?_, fun ω g hg => ?_, fun ω g hg => ?_⟩
  · by_cases h : ∀ i : S, ((F.lens i).get ω).isSome
    · have h' : ∀ i : S, ((F.lens i).get (F.writeOn S g ω)).isSome := fun i => by
        rw [F.isSome_get_writeOn]; exact h i
      simp only [lensOn, if_pos h, dif_pos h, dif_pos h', Option.map_some, Option.some.injEq]
      funext i
      apply Option.some.inj
      rw [Option.some_get (h' i), F.get_writeOn_of_mem, ← Option.some_get (h i)]
      rfl
    · simp only [lensOn, if_neg h, dif_neg h, Option.map_none]
  · by_cases h : ∀ i : S, ((F.lens i).get ω).isSome
    · have h' : ∀ i : S, ((F.lens i).get (F.writeOn S g ω)).isSome := fun i => by
        rw [F.isSome_get_writeOn]; exact h i
      simp only [lensOn, if_pos h, if_pos h']
      rw [F.writeOn_eq_foldWrite, F.writeOn_eq_foldWrite, F.writeOn_eq_foldWrite]
      refine F.foldWrite_foldWrite_of_subset _ _ ω (nodup_map_fst_attach S g') fun q hq => ?_
      obtain ⟨hqS, _⟩ := (mem_map_attach_iff S g q).mp hq
      exact ⟨g' ⟨q.1, hqS⟩, (mem_map_attach_iff S g' _).mpr ⟨hqS, rfl⟩⟩
    · simp only [lensOn, if_neg h]
  · have hspec := F.lensOn_get_eq_some_iff.mp hg
    have h : ∀ i : S, ((F.lens i).get ω).isSome := fun i => by rw [hspec i]; rfl
    simp only [lensOn, if_pos h]
    rw [F.writeOn_eq_foldWrite]
    refine F.foldWrite_eq_self _ ω fun p hp => ?_
    obtain ⟨hpS, hp2⟩ := (mem_map_attach_iff S g p).mp hp
    rw [hp2]
    exact hspec ⟨p.1, hpS⟩
  · obtain ⟨i, hi, hnone⟩ := F.lensOn_get_eq_none_iff.mp hg
    have h : ¬ ∀ j : S, ((F.lens j).get ω).isSome := fun hall => by
      have := hall ⟨i, hi⟩
      rw [hnone] at this
      exact Bool.false_ne_true this
    simp only [lensOn, if_neg h]

/-- The joint field of `S` is independent of every field independent of all sites of `S`. -/
theorem lensOn_indep_of {S : Finset ι} {ℓ : TC.Lens Ω W} (h : ∀ i ∈ S, (F.lens i).Indep ℓ) :
    (F.lensOn S).Indep ℓ := by
  have hget : ∀ ω w (i : S), (F.lens i.1).get (ℓ.set ω w) = (F.lens i.1).get ω :=
    fun ω w i => (h i.1 i.2).get_left_set_right ω w
  have hind : ∀ (g : S → V), ∀ p ∈ S.attach.toList.map (fun i : S => (i.1, g i)),
      (F.lens p.1).Indep ℓ := fun g p hp =>
    h p.1 ((mem_map_attach_iff S g p).mp hp).1
  refine ⟨fun ω w => ?_, fun ω g => ?_, fun ω g w => ?_⟩
  · have hiff : (∀ i : S, ((F.lens i.1).get (ℓ.set ω w)).isSome) ↔
        (∀ i : S, ((F.lens i.1).get ω).isSome) := by
      simp only [hget]
    by_cases hp : ∀ i : S, ((F.lens i.1).get ω).isSome
    · simp only [lensOn, dif_pos hp, hget]
    · simp only [lensOn, dif_neg (mt hiff.mp hp), dif_neg hp]
  · by_cases hp : ∀ i : S, ((F.lens i.1).get ω).isSome
    · simp only [lensOn, if_pos hp]
      rw [F.writeOn_eq_foldWrite]
      exact F.get_foldWrite_indep _ ω (hind g)
    · simp only [lensOn, if_neg hp]
  · have hiff : (∀ i : S, ((F.lens i.1).get (ℓ.set ω w)).isSome) ↔
        (∀ i : S, ((F.lens i.1).get ω).isSome) := by
      simp only [hget]
    by_cases hp : ∀ i : S, ((F.lens i.1).get ω).isSome
    · simp only [lensOn, if_pos (hiff.mpr hp), if_pos hp]
      rw [F.writeOn_eq_foldWrite, F.writeOn_eq_foldWrite]
      exact (F.set_foldWrite_comm _ ω w (hind g)).symm
    · simp only [lensOn, if_neg (mt hiff.mp hp), if_neg hp]

/-- The joint fields of disjoint sets of sites are independent. -/
theorem lensOn_indep {S T : Finset ι} (h : Disjoint S T) : (F.lensOn S).Indep (F.lensOn T) :=
  F.lensOn_indep_of fun i hi => (F.lensOn_indep_of fun j hj =>
    F.indep j i fun hji => Finset.disjoint_left.mp h hi (hji ▸ hj)).symm

end Lens

/-! ### Local matrices on words -/

section Twist

variable [Fintype κ] [DecidableEq κ]

/-- The sign twist: `1` for symmetrizers (`t = false`), `sign σ` for antisymmetrizers
(`t = true`). -/
def twist (t : Bool) (σ : Equiv.Perm κ) : ℂ :=
  if t then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1

theorem twist_false (σ : Equiv.Perm κ) : twist false σ = 1 := rfl

theorem twist_true (σ : Equiv.Perm κ) : twist true σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := rfl

theorem twist_one (t : Bool) : twist t (1 : Equiv.Perm κ) = 1 := by
  cases t <;> simp [twist]

theorem twist_mul (t : Bool) (σ τ : Equiv.Perm κ) :
    twist t (σ * τ) = twist t σ * twist t τ := by
  cases t <;> simp [twist]

theorem twist_inv (t : Bool) (σ : Equiv.Perm κ) : twist t σ⁻¹ = twist t σ := by
  cases t <;> simp [twist]

theorem twist_mul_self (t : Bool) (σ : Equiv.Perm κ) : twist t σ * twist t σ = 1 := by
  cases t
  · simp [twist]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [twist, h]

theorem star_twist (t : Bool) (σ : Equiv.Perm κ) : star (twist t σ) = twist t σ := by
  cases t <;> simp [twist]

end Twist

/-- Precomposition of words `κ → V` with a permutation of the positions. -/
def wordEquiv (σ : Equiv.Perm κ) : Equiv.Perm (κ → V) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

/-- The word permutation matrix: entry `(x, y)` is `[x ∘ σ = y]` (it moves the letter at
position `i` to position `σ i`; the convention of `PBT.siteMatrix`). -/
def wordMat [Fintype κ] [DecidableEq V] (σ : Equiv.Perm κ) : Matrix (κ → V) (κ → V) ℂ :=
  (wordEquiv σ).permMatrix ℂ

/-- The symmetrizer (`t = false`) or antisymmetrizer (`t = true`) on words `κ → V`:
`(|κ|!)⁻¹ ∑_σ twist t σ • wordMat σ`, the projection onto `Sym^{|κ|}(ℂ^V)` resp. `Λ^{|κ|}(ℂ^V)`. -/
def symMat [Fintype κ] [DecidableEq κ] [DecidableEq V] (t : Bool) : Matrix (κ → V) (κ → V) ℂ :=
  ((Fintype.card κ).factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm κ, twist t σ • wordMat σ

section Local

variable [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V]

theorem wordMat_apply (σ : Equiv.Perm κ) (x y : κ → V) :
    wordMat σ x y = if x ∘ σ = y then 1 else 0 := by
  simp only [wordMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, wordEquiv, Equiv.coe_fn_mk]

theorem wordMat_one : wordMat (V := V) (1 : Equiv.Perm κ) = 1 := by
  ext x y
  rw [wordMat_apply, Matrix.one_apply]
  rfl

/-- `wordMat` is multiplicative. -/
theorem wordMat_mul (σ τ : Equiv.Perm κ) :
    wordMat (V := V) (σ * τ) = wordMat σ * wordMat τ := by
  ext x z
  rw [wordMat_apply, Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)]
  · rw [wordMat_apply, if_pos rfl, one_mul, wordMat_apply]
    rfl
  · intro y _ hy
    rw [wordMat_apply, if_neg (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem wordMat_conjTranspose (σ : Equiv.Perm κ) : (wordMat (V := V) σ)ᴴ = wordMat σ⁻¹ := by
  ext x y
  rw [Matrix.conjTranspose_apply, wordMat_apply, wordMat_apply]
  have hiff : y ∘ σ = x ↔ x ∘ (σ⁻¹ : Equiv.Perm κ) = y := by
    constructor
    · intro h; funext i; rw [← h]; change y (σ (σ⁻¹ i)) = y i; simp
    · intro h; funext i; rw [← h]; change x (σ⁻¹ (σ i)) = x i; simp
  by_cases h : x ∘ (σ⁻¹ : Equiv.Perm κ) = y
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

theorem symMat_isHermitian (t : Bool) : (symMat (κ := κ) (V := V) t).IsHermitian := by
  show (symMat (κ := κ) (V := V) t)ᴴ = symMat t
  rw [symMat, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm κ)) _ _ fun σ => ?_
  rw [Matrix.conjTranspose_smul, star_twist, wordMat_conjTranspose]
  exact congrArg (· • wordMat σ⁻¹) (twist_inv t σ).symm

theorem wordMat_mul_symMat (t : Bool) (σ : Equiv.Perm κ) :
    wordMat σ * symMat (V := V) t = twist t σ • symMat t := by
  rw [symMat, Matrix.mul_smul, Matrix.mul_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  change wordMat σ * (twist t τ • wordMat τ) =
    twist t σ • (twist t (σ * τ) • wordMat (σ * τ))
  rw [Matrix.mul_smul, ← wordMat_mul, smul_smul, twist_mul, ← mul_assoc, twist_mul_self, one_mul]

theorem symMat_mul_wordMat (t : Bool) (σ : Equiv.Perm κ) :
    symMat (V := V) t * wordMat σ = twist t σ • symMat t := by
  have h := congrArg Matrix.conjTranspose (wordMat_mul_symMat (V := V) t σ⁻¹)
  rw [Matrix.conjTranspose_mul, (symMat_isHermitian (κ := κ) (V := V) t).eq,
    wordMat_conjTranspose, inv_inv, Matrix.conjTranspose_smul, star_twist, twist_inv,
    (symMat_isHermitian (κ := κ) (V := V) t).eq] at h
  exact h

/-- The (anti)symmetrizer is idempotent. -/
theorem symMat_mul_self (t : Bool) : symMat (κ := κ) (V := V) t * symMat t = symMat t := by
  have hterm : ∀ σ : Equiv.Perm κ, (twist t σ • wordMat (V := V) σ) * symMat t = symMat t := by
    intro σ
    rw [Matrix.smul_mul, wordMat_mul_symMat, smul_smul, twist_mul_self, one_smul]
  calc symMat (κ := κ) (V := V) t * symMat t
      = (((Fintype.card κ).factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm κ, twist t σ • wordMat σ) *
          symMat t := by rw [symMat]
    _ = ((Fintype.card κ).factorial : ℂ)⁻¹ •
          ∑ σ : Equiv.Perm κ, (twist t σ • wordMat (V := V) σ) * symMat t := by
        rw [Matrix.smul_mul, Matrix.sum_mul]
    _ = ((Fintype.card κ).factorial : ℂ)⁻¹ • ∑ _σ : Equiv.Perm κ, symMat (V := V) t := by
        rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    _ = symMat t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

theorem symMat_posSemidef (t : Bool) : (symMat (κ := κ) (V := V) t).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (symMat (κ := κ) (V := V) t)
  rwa [(symMat_isHermitian (κ := κ) (V := V) t).eq, symMat_mul_self] at h

/-- For `κ = Fin n` the symmetrizer is QIT's `symmetricProjectionMatrix` on `TensorPower V n`. -/
theorem symMat_false_submatrix_tensorPowerEquiv (n : ℕ) :
    (symMat (κ := Fin n) (V := V) false).submatrix (QIT.tensorPowerEquiv n)
        (QIT.tensorPowerEquiv n) =
      QIT.symmetricProjectionMatrix (a := V) n := by
  rw [symMat, QIT.symmetricProjectionMatrix_eq_perm_average, Fintype.card_perm, Fintype.card_fin]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    twist_false, one_smul]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [wordMat_apply, Equiv.inv_apply]
  simp only [QIT.permutationMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    symm
    apply (QIT.tensorPowerEquiv n).injective
    funext i
    rw [QIT.tensorPowerEquiv_permEquiv, inv_inv]
    exact (congrFun h i).symm
  · intro h
    funext i
    have := congrFun (congrArg (QIT.tensorPowerEquiv n) h.symm) i
    rw [QIT.tensorPowerEquiv_permEquiv, inv_inv] at this
    exact this.symm

/-- `Tr Π^{sym} = dim Sym^{|κ|}(ℂ^V) = C(|κ| + |V| - 1, |κ|)` (plan `[L8]`(2), `[L9]`(4)).
Edge cases: `κ` empty gives `1`; `V` empty and `κ` nonempty gives `0`. -/
theorem trace_symMat_false :
    (symMat (κ := κ) (V := V) false).trace =
      ((Fintype.card κ + Fintype.card V - 1).choose (Fintype.card κ) : ℂ) := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hV0 : Fintype.card V = 0 := Fintype.card_eq_zero
    cases isEmpty_or_nonempty κ with
    | inl hκ =>
      have hκ0 : Fintype.card κ = 0 := Fintype.card_eq_zero
      rw [hκ0, hV0]
      simp only [Nat.choose_zero_right, Nat.cast_one, Matrix.trace, Matrix.diag_apply, symMat,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, twist_false, one_smul]
      rw [hκ0, Nat.factorial_zero, Nat.cast_one, inv_one]
      have h1 : Fintype.card (κ → V) = 1 := by simp
      have hperm : ∀ σ : Equiv.Perm κ, σ = 1 := fun σ => Subsingleton.elim σ 1
      simp only [wordMat_apply, hperm, Equiv.Perm.coe_one, Function.comp_id,
        if_true, Finset.sum_const, Finset.card_univ, Fintype.card_perm, hκ0, Nat.factorial_zero,
        nsmul_eq_mul, mul_one, h1, Nat.cast_one]
    | inr hκ =>
      have hpos : 0 < Fintype.card κ := Fintype.card_pos
      have hlt : Fintype.card κ + Fintype.card V - 1 < Fintype.card κ := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      haveI : IsEmpty (κ → V) := ⟨fun f => hV.false (f (Classical.arbitrary κ))⟩
      simp [Matrix.trace]
  | inr hV =>
    let n := Fintype.card κ
    let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let eW : (Fin n → V) ≃ (κ → V) := Equiv.arrowCongr e (Equiv.refl V)
    have hsub : (symMat (κ := κ) (V := V) false).submatrix eW eW =
        symMat (κ := Fin n) (V := V) false := by
      ext x y
      simp only [Matrix.submatrix_apply, symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        twist_false, one_smul, Fintype.card_fin]
      congr 1
      refine Fintype.sum_equiv (e.permCongr).symm _ _ fun σ => ?_
      rw [wordMat_apply, wordMat_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h; funext i
        have := congrFun h (e i)
        simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_symm] using this
      · intro h; funext j
        have := congrFun h (e.symm j)
        simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_symm] using this
    have htr1 : ((symMat (κ := Fin n) (V := V) false).submatrix (QIT.tensorPowerEquiv n)
        (QIT.tensorPowerEquiv n)).trace = (symMat (κ := Fin n) (V := V) false).trace :=
      Fintype.sum_equiv (QIT.tensorPowerEquiv n) _ _ fun _ => rfl
    have htr2 : ((symMat (κ := κ) (V := V) false).submatrix eW eW).trace =
        (symMat (κ := κ) (V := V) false).trace :=
      Fintype.sum_equiv eW _ _ fun _ => rfl
    have htr : (symMat (κ := κ) (V := V) false).trace =
        (QIT.symmetricProjectionMatrix (a := V) n).trace := by
      rw [← symMat_false_submatrix_tensorPowerEquiv n, htr1, ← hsub, htr2]
    rw [htr, QIT.symmetricProjectionMatrix_trace_eq_profile_card,
      QIT.tensorPowerProfile_card_eq_choose (a := V) n]

/-- `Tr Π^{anti} = dim Λ^{|κ|}(ℂ^V) = C(|V|, |κ|)`. -/
theorem trace_symMat_true :
    (symMat (κ := κ) (V := V) true).trace = ((Fintype.card V).choose (Fintype.card κ) : ℂ) := by
  have hdiag : ∀ x : κ → V,
      symMat true x x =
        if Function.Injective x then ((Fintype.card κ).factorial : ℂ)⁻¹ else 0 := by
    intro x
    simp only [symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, wordMat_apply]
    by_cases hinj : Function.Injective x
    · rw [if_pos hinj, Finset.sum_eq_single (1 : Equiv.Perm κ)]
      · simp [twist_one]
      · intro σ _ hσ
        have hne : x ∘ σ ≠ x := fun h => hσ (Equiv.ext fun i => hinj (congrFun h i))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hinj]
      have hnot : ∃ i j : κ, i ≠ j ∧ x i = x j := by
        unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨i, j, hxy, hne⟩ := hinj
        exact ⟨i, j, hne, hxy⟩
      obtain ⟨i, j, hij, hxy⟩ := hnot
      let τ : Equiv.Perm κ := Equiv.swap i j
      have hxτ : x ∘ τ = x := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [τ, hxy]
        · by_cases hkj : k = j
          · subst hkj; simp [τ, hxy.symm]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hsignτ : twist true τ = -1 := by
        simp [twist_true, τ, Equiv.Perm.sign_swap hij]
      set S : ℂ := ∑ σ : Equiv.Perm κ, twist true σ * if x ∘ σ = x then 1 else 0
      have hneg : S = -S := by
        calc S = ∑ σ : Equiv.Perm κ, twist true (τ * σ) * if x ∘ (τ * σ) = x then 1 else 0 :=
              (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl).symm
          _ = ∑ σ : Equiv.Perm κ, -(twist true σ * if x ∘ σ = x then 1 else 0) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hcomp : x ∘ (τ * σ) = x ∘ σ := by
                change (x ∘ τ) ∘ σ = x ∘ σ
                rw [hxτ]
              rw [twist_mul, hsignτ, hcomp, neg_one_mul, neg_mul]
          _ = -S := Finset.sum_neg_distrib _
      have hS0 : S = 0 := by
        have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hS0, mul_zero]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : κ → V => Function.Injective x).card =
      Fintype.card (κ ↪ V) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun f => ⟨f.1, f.2⟩
        invFun := fun f => ⟨f.1, f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Fintype.card_embedding_eq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hne : ((Fintype.card κ).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_comm ((Fintype.card κ).factorial : ℂ), mul_assoc, mul_inv_cancel₀ hne, mul_one]

end Local

/-! ### Permutations and (anti)symmetrizers of sites -/

section Ops

variable [DecidableEq Ω] [DecidableEq ι] [Fintype V] [DecidableEq V] (F : SiteFamily Ω ι V)

/-- The permutation `σ` of the sites of `S`, acting on `Ω` (`0` where a site of `S` is absent). -/
def permAt (S : Finset ι) (σ : Equiv.Perm S) : Matrix Ω Ω ℂ :=
  (F.lensOn S).op (wordMat σ)

/-- The symmetrizer (`t = false`, the plan's `symProjAt S`) or antisymmetrizer (`t = true`) of
the sites of `S`, acting on `Ω` (`Π_S ⊗ I`, and `0` where a site of `S` is absent). -/
def symProjAt (t : Bool) (S : Finset ι) : Matrix Ω Ω ℂ :=
  (F.lensOn S).op (symMat t)

theorem symProjAt_eq_sum (t : Bool) (S : Finset ι) :
    F.symProjAt t S =
      ((S.card.factorial : ℕ) : ℂ)⁻¹ • ∑ σ : Equiv.Perm S, twist t σ • F.permAt S σ := by
  simp only [symProjAt, symMat, permAt, TC.Lens.op_smul, TC.Lens.op_sum, Fintype.card_coe]

/-- The (anti)symmetrizer of no sites is the identity. -/
theorem symProjAt_empty (t : Bool) : F.symProjAt t ∅ = 1 := by
  rw [symProjAt_eq_sum, Finset.card_empty, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  have hperm : (Finset.univ : Finset (Equiv.Perm (∅ : Finset ι))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim σ 1
  rw [hperm, Finset.sum_singleton, twist_one, one_smul, permAt, wordMat_one]
  ext ω ω'
  have hg : ∀ a : Ω, (F.lensOn ∅).get a =
      some (fun i : (∅ : Finset ι) => (Finset.notMem_empty i.1 i.2).elim) := by
    intro a
    rw [lensOn_get_eq_some_iff]
    intro i; exact (Finset.notMem_empty i.1 i.2).elim
  have hs : ∀ (a : Ω) (g : (∅ : Finset ι) → V), (F.lensOn ∅).set a g = a := by
    intro a g
    simp [lensOn, writeOn]
  rw [TC.Lens.op_apply, TC.Lens.link_of_get (hg ω) (hg ω'), hs, Matrix.one_apply]
  by_cases h : ω = ω'
  · simp [h, Matrix.one_apply]
  · simp [h]

private def extPerm {A U : Finset ι} (hAU : A ⊆ U) (α : Equiv.Perm A) : Equiv.Perm U :=
  let e : A ≃ {x : U // x.1 ∈ A} :=
    { toFun := fun i => ⟨⟨i.1, hAU i.2⟩, i.2⟩
      invFun := fun j => ⟨j.1.1, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  Equiv.Perm.ofSubtype (e.permCongr α)

private theorem ofSubtype_extPerm {A U : Finset ι} (hAU : A ⊆ U) (α : Equiv.Perm A) :
    Equiv.Perm.ofSubtype (extPerm hAU α) = Equiv.Perm.ofSubtype α := by
  let e : A ≃ {x : U // x.1 ∈ A} :=
    { toFun := fun i => ⟨⟨i.1, hAU i.2⟩, i.2⟩
      invFun := fun j => ⟨j.1.1, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ext x
  by_cases hx : x ∈ A
  · have hxU : x ∈ U := hAU hx
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hxU, Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    change (Equiv.Perm.ofSubtype (e.permCongr α) ⟨x, hxU⟩).1 = (α ⟨x, hx⟩).1
    rw [Equiv.Perm.ofSubtype_apply_of_mem (e.permCongr α) (show (⟨x, hxU⟩ : U).1 ∈ A from hx)]
    rfl
  · by_cases hxU : x ∈ U
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hxU, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
      change (Equiv.Perm.ofSubtype (e.permCongr α) ⟨x, hxU⟩).1 = x
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (e.permCongr α)
        (show ¬(⟨x, hxU⟩ : U).1 ∈ A from hx)]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hxU, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]

private theorem extPerm_apply_of_mem {A U : Finset ι} (hAU : A ⊆ U) (α : Equiv.Perm A)
    (j : U) (hj : j.1 ∈ A) :
    (extPerm hAU α j).1 = (α ⟨j.1, hj⟩).1 := by
  have h := congrArg (fun f : Equiv.Perm ι => f j.1) (ofSubtype_extPerm hAU α)
  simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ j.2, Equiv.Perm.ofSubtype_apply_of_mem _ hj]
    using h

private theorem extPerm_apply_of_not_mem {A U : Finset ι} (hAU : A ⊆ U)
    (α : Equiv.Perm A) (j : U) (hj : j.1 ∉ A) :
    extPerm hAU α j = j := by
  apply Subtype.ext
  have h := congrArg (fun f : Equiv.Perm ι => f j.1) (ofSubtype_extPerm hAU α)
  simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ j.2, Equiv.Perm.ofSubtype_apply_of_not_mem _ hj]
    using h

private theorem twist_extPerm {A U : Finset ι} (hAU : A ⊆ U)
    (t : Bool) (α : Equiv.Perm A) : twist t (extPerm hAU α) = twist t α := by
  cases t
  · rfl
  · simp only [twist_true, extPerm, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

private theorem ofSubtype_mul_eq {U : Finset ι} (π₁ π₂ : Equiv.Perm U) :
    Equiv.Perm.ofSubtype (π₁ * π₂) = Equiv.Perm.ofSubtype π₁ * Equiv.Perm.ofSubtype π₂ := by
  ext x
  by_cases hx : x ∈ U
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    change (π₁ (π₂ ⟨x, hx⟩)).1 = Equiv.Perm.ofSubtype π₁ (Equiv.Perm.ofSubtype π₂ x)
    rw [Equiv.Perm.ofSubtype_apply_of_mem π₂ hx, Equiv.Perm.ofSubtype_apply_of_mem π₁ (π₂ ⟨x, hx⟩).2]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
    change x = Equiv.Perm.ofSubtype π₁ (Equiv.Perm.ofSubtype π₂ x)
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem π₂ hx, Equiv.Perm.ofSubtype_apply_of_not_mem π₁ hx]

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

private theorem permAt_mul_permAt [Fintype Ω] {A B U : Finset ι} (hA : A ⊆ U) (hB : B ⊆ U)
    (hU : U = A ∪ B) (α : Equiv.Perm A) (β : Equiv.Perm B) :
    F.permAt A α * F.permAt B β = F.permAt U (extPerm hA α * extPerm hB β) := by
  ext ω ω''
  by_cases hpres : ∀ i : U, ((F.lens i.1).get ω).isSome
  · have hpresA : ∀ i : A, ((F.lens i.1).get ω).isSome := fun i => hpres ⟨i.1, hA i.2⟩
    let g : U → V := fun i => ((F.lens i.1).get ω).get (hpres i)
    have hgetU : (F.lensOn U).get ω = some g := by
      rw [F.lensOn_get_eq_some_iff]; intro i; exact (Option.some_get (hpres i)).symm
    have hgetA : (F.lensOn A).get ω = some (fun i : A => g ⟨i.1, hA i.2⟩) := by
      rw [F.lensOn_get_eq_some_iff]; intro i; exact (Option.some_get (hpres ⟨i.1, hA i.2⟩)).symm
    rw [permAt, permAt, TC.Lens.op_mul_apply_of_get (F.lensOn_lawful A) hgetA]
    rw [Finset.sum_eq_single (fun i : A => g (extPerm hA α ⟨i.1, hA i.2⟩))]
    · have hword1 : wordMat α (fun i : A => g ⟨i.1, hA i.2⟩)
          (fun i : A => g (extPerm hA α ⟨i.1, hA i.2⟩)) = 1 := by
        rw [wordMat_apply]
        refine if_pos (funext fun i => ?_)
        change g ⟨(α i).1, hA (α i).2⟩ = g (extPerm hA α ⟨i.1, hA i.2⟩)
        congr 1; apply Subtype.ext
        exact (extPerm_apply_of_mem hA α ⟨i.1, hA i.2⟩ i.2).symm
      have hsetA : (F.lensOn A).set ω (fun i : A => g (extPerm hA α ⟨i.1, hA i.2⟩)) =
          F.writeOn U (g ∘ extPerm hA α) ω := by
        simp only [lensOn, if_pos hpresA]
        have heq := F.writeOn_writeOn A U (fun i : A => g (extPerm hA α ⟨i.1, hA i.2⟩)) g ω
        have hself : F.writeOn U g ω = ω := by
          rw [F.writeOn_eq_foldWrite]
          refine F.foldWrite_eq_self _ ω fun p hp => ?_
          obtain ⟨hpU, hp2⟩ := (mem_map_attach_iff U g p).mp hp
          rw [hp2]; exact (Option.some_get (hpres ⟨p.1, hpU⟩)).symm
        rw [hself] at heq
        rw [heq, F.writeOn_eq_foldWrite U (g ∘ extPerm hA α) ω]
        refine F.writeOn_eq_foldWrite_of_perm _ _ _ ω ?_
        let f₁ : (A ∪ U : Finset ι) → V := fun i =>
          if hS : i.1 ∈ A then g (extPerm hA α ⟨i.1, hA hS⟩)
          else g ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hS⟩
        refine (List.perm_ext_iff_of_nodup
          ((nodup_map_fst_attach (A ∪ U) f₁).of_map Prod.fst)
          ((nodup_map_fst_attach U (g ∘ extPerm hA α)).of_map Prod.fst)).mpr fun p => ?_
        rw [mem_map_attach_iff, mem_map_attach_iff]
        constructor
        · rintro ⟨hAU, hp2⟩
          have hU' : p.1 ∈ U := (Finset.union_eq_right.mpr hA) ▸ hAU
          refine ⟨hU', ?_⟩
          rw [hp2]
          by_cases hi : p.1 ∈ A
          · simp [f₁, hi]
          · simp [f₁, hi, extPerm_apply_of_not_mem hA α ⟨p.1, hU'⟩ hi]
        · rintro ⟨hU', hp2⟩
          refine ⟨Finset.mem_union_right A hU', ?_⟩
          rw [hp2]
          by_cases hi : p.1 ∈ A
          · simp [f₁, hi]
          · simp [f₁, hi, extPerm_apply_of_not_mem hA α ⟨p.1, hU'⟩ hi]
      rw [hword1, one_mul, hsetA]
      let ω₁ := F.writeOn U (g ∘ extPerm hA α) ω
      have hpres₁ : ∀ i : U, ((F.lens i.1).get ω₁).isSome := fun i => by
        rw [F.isSome_get_writeOn]; exact hpres i
      have hgetU₁ : (F.lensOn U).get ω₁ = some (g ∘ extPerm hA α) := by
        rw [F.lensOn_get_eq_some_iff]
        intro i
        rw [F.get_writeOn_of_mem, (Option.some_get (hpres i)).symm]
        rfl
      have hgetB₁ : (F.lensOn B).get ω₁ =
          some (fun i : B => g (extPerm hA α ⟨i.1, hB i.2⟩)) := by
        rw [F.lensOn_get_eq_some_iff]
        intro i
        exact F.lensOn_get_eq_some_iff.mp hgetU₁ ⟨i.1, hB i.2⟩
      have hsetB : ∀ h' : B → V,
          (F.lensOn B).set ω₁ h' =
            F.writeOn U (fun i => if hi : i.1 ∈ B then h' ⟨i.1, hi⟩ else g (extPerm hA α i)) ω := by
        intro h'
        have hpresB₁ : ∀ i : B, ((F.lens i.1).get ω₁).isSome := fun i => hpres₁ ⟨i.1, hB i.2⟩
        simp only [lensOn, if_pos hpresB₁]
        rw [F.writeOn_writeOn B U h' (g ∘ extPerm hA α) ω, F.writeOn_eq_foldWrite U _ ω]
        refine F.writeOn_eq_foldWrite_of_perm _ _ _ ω ?_
        let f₁ : (B ∪ U : Finset ι) → V := fun i =>
          if hS : i.1 ∈ B then h' ⟨i.1, hS⟩
          else g (extPerm hA α ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hS⟩)
        let f₂ : U → V := fun i => if hi : i.1 ∈ B then h' ⟨i.1, hi⟩ else g (extPerm hA α i)
        refine (List.perm_ext_iff_of_nodup
          ((nodup_map_fst_attach (B ∪ U) f₁).of_map Prod.fst)
          ((nodup_map_fst_attach U f₂).of_map Prod.fst)).mpr fun p => ?_
        rw [mem_map_attach_iff, mem_map_attach_iff]
        constructor
        · rintro ⟨hBU, hp2⟩
          have hU' : p.1 ∈ U := (Finset.union_eq_right.mpr hB) ▸ hBU
          exact ⟨hU', by simpa [f₁, f₂] using hp2⟩
        · rintro ⟨hU', hp2⟩
          exact ⟨Finset.mem_union_right B hU', by simpa [f₁, f₂] using hp2⟩
      simp only [permAt, TC.Lens.op_apply]
      by_cases hex : ω'' = F.writeOn U (g ∘ (extPerm hA α * extPerm hB β)) ω
      · subst hex
        have hlinkU : (F.lensOn U).link ω (F.writeOn U (g ∘ (extPerm hA α * extPerm hB β)) ω) =
            some (g, g ∘ (extPerm hA α * extPerm hB β)) := by
          rw [TC.Lens.link_eq_some_iff (F.lensOn_lawful U)]
          exact ⟨hgetU, by simp only [lensOn, if_pos hpres]⟩
        have hlinkB : (F.lensOn B).link ω₁ (F.writeOn U (g ∘ (extPerm hA α * extPerm hB β)) ω) =
            some (fun i : B => g (extPerm hA α ⟨i.1, hB i.2⟩),
                  fun i : B => g ((extPerm hA α * extPerm hB β) ⟨i.1, hB i.2⟩)) := by
          rw [TC.Lens.link_eq_some_iff (F.lensOn_lawful B)]
          refine ⟨hgetB₁, ?_⟩
          rw [hsetB]
          refine congrArg (fun f => F.writeOn U f ω) (funext fun i => ?_)
          by_cases hi : i.1 ∈ B
          · simp [hi]
          · simp [hi, extPerm_apply_of_not_mem hB β i hi]
        rw [hlinkB, hlinkU, Option.elim_some, Option.elim_some, wordMat_apply, wordMat_apply]
        have h1 : (fun i : B => g (extPerm hA α ⟨(β i).1, hB (β i).2⟩)) =
            (fun i : B => g ((extPerm hA α * extPerm hB β) ⟨i.1, hB i.2⟩)) := by
          funext i; rw [Equiv.Perm.mul_apply]; congr 1; congr 1; apply Subtype.ext
          exact (extPerm_apply_of_mem hB β ⟨i.1, hB i.2⟩ i.2).symm
        dsimp only [Function.comp_def]
        rw [if_pos h1, if_pos rfl]
      · have hlinkU : (F.lensOn U).link ω ω'' = none ∨
            ∃ h'', (F.lensOn U).link ω ω'' = some (g, h'') ∧
              h'' ≠ g ∘ (extPerm hA α * extPerm hB β) := by
          cases hl : (F.lensOn U).link ω ω'' with
          | none => left; rfl
          | some p =>
            right
            obtain ⟨p1, p2⟩ := p
            obtain ⟨hg1, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful U)).mp hl
            have hp1 : p1 = g := Option.some.inj (hg1.symm.trans hgetU)
            subst hp1
            refine ⟨p2, rfl, fun heq => hex ?_⟩
            subst heq
            simp only [lensOn, if_pos hpres] at hset
            exact hset.symm
        have hrhs : ((F.lensOn U).link ω ω'').elim 0
            (fun p => wordMat (extPerm hA α * extPerm hB β) p.1 p.2) = 0 := by
          rcases hlinkU with hnone | ⟨h'', hsome, hne⟩
          · rw [hnone, Option.elim_none]
          · rw [hsome, Option.elim_some, wordMat_apply, if_neg (Ne.symm hne)]
        rw [hrhs]
        cases hlB : (F.lensOn B).link ω₁ ω'' with
        | none => rfl
        | some p =>
          obtain ⟨p1, p2⟩ := p
          obtain ⟨hg1, hset⟩ := (TC.Lens.link_eq_some_iff (F.lensOn_lawful B)).mp hlB
          have hp1 : p1 = (fun i : B => g (extPerm hA α ⟨i.1, hB i.2⟩)) :=
            Option.some.inj (hg1.symm.trans hgetB₁)
          subst hp1
          rw [Option.elim_some, wordMat_apply]
          split_ifs with hmatch
          · exfalso; apply hex
            rw [← hset, hsetB]
            refine congrArg (fun f => F.writeOn U f ω) (funext fun i => ?_)
            by_cases hi : i.1 ∈ B
            · have hm := congrFun hmatch ⟨i.1, hi⟩
              dsimp only [Function.comp_apply] at hm
              simp only [hi, dif_pos, ← hm, Function.comp_apply, Equiv.Perm.mul_apply]
              congr 1; congr 1; apply Subtype.ext
              exact (extPerm_apply_of_mem hB β i hi).symm
            · simp [hi, extPerm_apply_of_not_mem hB β i hi]
          · rfl
    · intro g' _ hg'
      have hne : (fun i : A => g ⟨i.1, hA i.2⟩) ∘ α ≠ g' := by
        intro h; apply hg'; rw [← h]; funext i
        change g ⟨(α i).1, hA (α i).2⟩ = g (extPerm hA α ⟨i.1, hA i.2⟩)
        congr 1; apply Subtype.ext
        exact (extPerm_apply_of_mem hA α ⟨i.1, hA i.2⟩ i.2).symm
      rw [wordMat_apply, if_neg hne, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · push Not at hpres
    obtain ⟨⟨j, hjU⟩, hjnone⟩ := hpres
    have hjnone' : (F.lens j).get ω = none := Option.not_isSome_iff_eq_none.mp hjnone
    have hrhs : (F.lensOn U).get ω = none :=
      F.lensOn_get_eq_none_iff.mpr ⟨j, hjU, hjnone'⟩
    rw [permAt, permAt, permAt, TC.Lens.op_apply, TC.Lens.link_of_get_left_eq_none hrhs,
      Option.elim_none]
    rw [hU, Finset.mem_union] at hjU
    rcases hjU with hjA | hjB
    · exact TC.Lens.op_mul_apply_of_get_eq_none
        (F.lensOn_get_eq_none_iff.mpr ⟨j, hjA, hjnone'⟩) _ _ _
    · by_cases hpresA : ∀ i : A, ((F.lens i.1).get ω).isSome
      · have hgetA : (F.lensOn A).get ω =
            some (fun i : A => ((F.lens i.1).get ω).get (hpresA i)) := by
          rw [F.lensOn_get_eq_some_iff]; intro i; exact (Option.some_get (hpresA i)).symm
        rw [TC.Lens.op_mul_apply_of_get (F.lensOn_lawful A) hgetA]
        refine Finset.sum_eq_zero fun g' _ => ?_
        have hnone' : (F.lens j).get ((F.lensOn A).set ω g') = none := by
          simp only [lensOn, if_pos hpresA]
          have hs := F.isSome_get_writeOn A g' ω j
          rw [hjnone', Option.isSome_none] at hs
          exact Option.not_isSome_iff_eq_none.mp (by rw [hs]; simp)
        rw [TC.Lens.op_apply,
          TC.Lens.link_of_get_left_eq_none (F.lensOn_get_eq_none_iff.mpr ⟨j, hjB, hnone'⟩),
          Option.elim_none, mul_zero]
      · push Not at hpresA
        obtain ⟨⟨k, hkA⟩, hknone⟩ := hpresA
        exact TC.Lens.op_mul_apply_of_get_eq_none
          (F.lensOn_get_eq_none_iff.mpr ⟨k, hkA, Option.not_isSome_iff_eq_none.mp hknone⟩) _ _ _

private theorem permAt_eq_of_ofSubtype_eq {U₁ U₂ : Finset ι} (hU : U₁ = U₂)
    {π₁ : Equiv.Perm U₁} {π₂ : Equiv.Perm U₂}
    (hπ : Equiv.Perm.ofSubtype π₁ = Equiv.Perm.ofSubtype π₂) :
    F.permAt U₁ π₁ = F.permAt U₂ π₂ := by
  subst hU
  have h : π₁ = π₂ := by
    ext ⟨x, hx⟩
    have := congrArg (fun f : Equiv.Perm ι => f x) hπ
    simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hx] using this
  rw [h]

theorem permAt_one (S : Finset ι) : F.permAt S 1 = (F.lensOn S).op 1 := by
  rw [permAt, wordMat_one]

theorem permAt_mul [Fintype Ω] (S : Finset ι) (σ τ : Equiv.Perm S) :
    F.permAt S (σ * τ) = F.permAt S σ * F.permAt S τ := by
  simp only [permAt]
  rw [wordMat_mul, TC.Lens.op_mul (F.lensOn_lawful S)]

theorem permAt_conjTranspose (S : Finset ι) (σ : Equiv.Perm S) :
    (F.permAt S σ)ᴴ = F.permAt S σ⁻¹ := by
  simp only [permAt]
  rw [TC.Lens.op_conjTranspose (F.lensOn_lawful S), wordMat_conjTranspose]

theorem symProjAt_isHermitian (t : Bool) (S : Finset ι) : (F.symProjAt t S).IsHermitian :=
  TC.Lens.op_isHermitian (F.lensOn_lawful S) (symMat_isHermitian t)

theorem symProjAt_mul_self [Fintype Ω] (t : Bool) (S : Finset ι) :
    F.symProjAt t S * F.symProjAt t S = F.symProjAt t S := by
  rw [symProjAt, ← TC.Lens.op_mul (F.lensOn_lawful S), symMat_mul_self]

theorem symProjAt_posSemidef [Fintype Ω] (t : Bool) (S : Finset ι) :
    (F.symProjAt t S).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (F.symProjAt t S)
  rwa [(F.symProjAt_isHermitian t S).eq, F.symProjAt_mul_self t S] at h

/-- Absorption: for `S ⊆ T`, `Π_T (Π_S ⊗ I) = Π_T` (same twist). -/
theorem symProjAt_mul_symProjAt_of_subset [Fintype Ω] (t : Bool) {S T : Finset ι}
    (hST : S ⊆ T) : F.symProjAt t T * F.symProjAt t S = F.symProjAt t T := by
  conv_lhs => rw [F.symProjAt_eq_sum t S]
  rw [Matrix.mul_smul, Matrix.mul_sum]
  have hterm : ∀ σ : Equiv.Perm S,
      F.symProjAt t T * (twist t σ • F.permAt S σ) = F.symProjAt t T := by
    intro σ
    rw [Matrix.mul_smul]
    conv_lhs => rw [F.symProjAt_eq_sum t T]
    conv_rhs => rw [F.symProjAt_eq_sum t T]
    rw [Matrix.smul_mul, Matrix.sum_mul, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    have hmul' : ∀ τ : Equiv.Perm T,
        F.permAt T τ * F.permAt S σ = F.permAt T (τ * extPerm hST σ) := fun τ => by
      have h1 := F.permAt_mul_permAt (Finset.Subset.refl T) hST
        (Finset.union_eq_left.mpr hST).symm τ σ
      refine h1.trans (F.permAt_eq_of_ofSubtype_eq rfl ?_)
      simp [ofSubtype_mul_eq, ofSubtype_extPerm]
    refine Fintype.sum_equiv (Equiv.mulRight (extPerm hST σ)) _ _ fun τ => ?_
    change twist t σ • (twist t τ • F.permAt T τ * F.permAt S σ) =
      twist t (τ * extPerm hST σ) • F.permAt T (τ * extPerm hST σ)
    rw [Matrix.smul_mul, hmul', smul_smul, twist_mul, twist_extPerm hST t σ, mul_comm (twist t σ)]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (S.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Absorption: for `S ⊆ T`, `(Π_S ⊗ I) Π_T = Π_T` (same twist). -/
theorem symProjAt_mul_symProjAt_of_subset' [Fintype Ω] (t : Bool) {S T : Finset ι}
    (hST : S ⊆ T) : F.symProjAt t S * F.symProjAt t T = F.symProjAt t T := by
  have h := congrArg Matrix.conjTranspose (F.symProjAt_mul_symProjAt_of_subset t hST)
  rwa [Matrix.conjTranspose_mul, (F.symProjAt_isHermitian t S).eq,
    (F.symProjAt_isHermitian t T).eq] at h

/-- Conjugation by a permutation of sites moves the (anti)symmetrized set:
`P_σ Π_T = Π_{σ(T)} P_σ`, where `σ` acts on the sites of `S` and fixes the others (`T` need not
be contained in `S`). -/
theorem permAt_mul_symProjAt [Fintype Ω] (t : Bool) (S : Finset ι) (σ : Equiv.Perm S)
    (T : Finset ι) :
    F.permAt S σ * F.symProjAt t T =
      F.symProjAt t (T.map (Equiv.Perm.ofSubtype σ).toEmbedding) * F.permAt S σ := by
  set σ' : Equiv.Perm ι := Equiv.Perm.ofSubtype σ
  set T' : Finset ι := T.map σ'.toEmbedding
  let eTT' : T ≃ T' :=
    { toFun := fun i => ⟨σ' i.1, Finset.mem_map_of_mem σ'.toEmbedding i.2⟩
      invFun := fun j => ⟨σ'⁻¹ j.1, by
        obtain ⟨i, hi, hix⟩ := Finset.mem_map.mp j.2
        rw [← hix, Equiv.toEmbedding_apply]
        simpa using hi⟩
      left_inv := fun i => Subtype.ext (by simp)
      right_inv := fun j => Subtype.ext (by simp) }
  have hU : S ∪ T = T' ∪ S := by
    ext x
    simp only [Finset.mem_union, T', Finset.mem_map, Equiv.toEmbedding_apply]
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [hx, false_or, or_false]
      constructor
      · intro hT; exact ⟨x, hT, Equiv.Perm.ofSubtype_apply_of_not_mem σ hx⟩
      · rintro ⟨y, hy, rfl⟩
        have hyS : y ∉ S := fun hyS => hx (by
          rw [Equiv.Perm.ofSubtype_apply_of_mem σ hyS]
          exact (σ ⟨y, hyS⟩).2)
        rwa [Equiv.Perm.ofSubtype_apply_of_not_mem σ hyS]
  rw [F.symProjAt_eq_sum t T, F.symProjAt_eq_sum t T', Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Finset.card_map]
  congr 1
  refine Fintype.sum_equiv eTT'.permCongr _ _ fun τ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have htw : twist t (eTT'.permCongr τ) = twist t τ := by
    cases t
    · rfl
    · simp only [twist_true, Equiv.Perm.sign_permCongr]
  rw [htw]
  congr 1
  rw [F.permAt_mul_permAt Finset.subset_union_left Finset.subset_union_right rfl σ τ,
      F.permAt_mul_permAt Finset.subset_union_left Finset.subset_union_right rfl
        (eTT'.permCongr τ) σ]
  refine F.permAt_eq_of_ofSubtype_eq hU ?_
  ext x
  simp only [ofSubtype_mul_eq, ofSubtype_extPerm, Equiv.Perm.mul_apply]
  by_cases hx : σ' x ∈ T'
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    have hxy : x = y := σ'.injective hyx.symm
    subst hxy
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hy]
    have hsym : eTT'.symm ⟨σ' x, hx⟩ = ⟨x, hy⟩ := Subtype.ext (by simp [eTT'])
    change σ' (τ ⟨x, hy⟩).1 = (eTT' (τ (eTT'.symm ⟨σ' x, hx⟩))).1
    rw [hsym]
    rfl
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
    have hxT : x ∉ T := fun hxT => hx (Finset.mem_map_of_mem σ'.toEmbedding hxT)
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hxT]

/-- (Anti)symmetrizers of disjoint sets of sites commute (any twists). -/
theorem commute_symProjAt_of_disjoint [Fintype Ω] (t t' : Bool) {S T : Finset ι}
    (h : Disjoint S T) : Commute (F.symProjAt t S) (F.symProjAt t' T) :=
  TC.Lens.op_commute (F.lensOn_lawful S) (F.lensOn_lawful T) (F.lensOn_indep h) _ _

/-- Operators on a field independent of the sites of `T` commute with `Π_T`. -/
theorem commute_op_symProjAt [Fintype Ω] [Fintype W] {ℓ : TC.Lens Ω W} (hℓ : ℓ.Lawful)
    {T : Finset ι} (h : ∀ i ∈ T, (F.lens i).Indep ℓ) (A : Matrix W W ℂ) (t : Bool) :
    Commute (ℓ.op A) (F.symProjAt t T) :=
  TC.Lens.op_commute hℓ (F.lensOn_lawful T) (F.lensOn_indep_of h).symm A _

/-- Relabelling the sites does not change the (anti)symmetrizers. -/
theorem comap_symProjAt [DecidableEq κ] (e : κ ↪ ι) (t : Bool) (S : Finset κ) :
    (F.comap e).symProjAt t S = F.symProjAt t (S.map e) := by
  let Se : Finset ι := S.map e
  let eS : S ≃ Se :=
    { toFun := fun i => ⟨e i.1, Finset.mem_map_of_mem e i.2⟩
      invFun := fun j => ⟨Classical.choose (Finset.mem_map.mp j.2),
        (Classical.choose_spec (Finset.mem_map.mp j.2)).1⟩
      left_inv := fun i => Subtype.ext (e.injective
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem e i.2))).2)
      right_inv := fun j => Subtype.ext
        (Classical.choose_spec (Finset.mem_map.mp j.2)).2 }
  let eW : (Se → V) ≃ (S → V) := Equiv.arrowCongr eS.symm (Equiv.refl V)
  have hget : ∀ ω, ((F.comap e).lensOn S).get ω = ((F.lensOn Se).get ω).map eW := by
    intro ω
    cases hg : (F.lensOn Se).get ω with
    | none =>
      obtain ⟨j, hj, hnone⟩ := F.lensOn_get_eq_none_iff.mp hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [Option.map_none, (F.comap e).lensOn_get_eq_none_iff]
      exact ⟨i, hi, hnone⟩
    | some g =>
      have hspec := F.lensOn_get_eq_some_iff.mp hg
      rw [Option.map_some, (F.comap e).lensOn_get_eq_some_iff]
      intro i
      exact hspec (eS i)
  have hset : ∀ ω g, ((F.comap e).lensOn S).set ω (eW g) = (F.lensOn Se).set ω g := by
    intro ω g
    have hiff : (∀ i : S, (((F.comap e).lens i.1).get ω).isSome) ↔
        (∀ j : Se, ((F.lens j.1).get ω).isSome) := by
      constructor
      · intro h j
        have hj := h (eS.symm j)
        have heq : e (eS.symm j).1 = j.1 := congrArg Subtype.val (eS.apply_symm_apply j)
        simpa [comap_lens, heq] using hj
      · intro h i
        exact h (eS i)
    by_cases hp : ∀ j : Se, ((F.lens j.1).get ω).isSome
    · simp only [lensOn, if_pos (hiff.mpr hp), if_pos hp]
      have hlhs : (F.comap e).writeOn S (eW g) ω =
          F.foldWrite (S.attach.toList.map fun i : S => (e i.1, g (eS i))) ω := by
        simp [writeOn, foldWrite, List.foldr_map, comap_lens, eW]
      rw [hlhs, F.writeOn_eq_foldWrite]
      refine F.foldWrite_perm ?_ ?_ ω
      · have hnd1 : (S.attach.toList.map fun i : S => (e i.1, g (eS i))).Nodup :=
          (Finset.nodup_toList S.attach).map fun i₁ i₂ h =>
            Subtype.ext (e.injective (Prod.mk.inj h).1)
        have hnd2 : (Se.attach.toList.map fun j : Se => (j.1, g j)).Nodup :=
          (nodup_map_fst_attach Se g).of_map Prod.fst
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => ?_
        rw [mem_map_attach_iff]
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨i, hp⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hp
          refine ⟨h1 ▸ (eS i).2, ?_⟩
          have : eS i = ⟨p.1, h1 ▸ (eS i).2⟩ := Subtype.ext h1
          rw [← h2]; exact congrArg g this
        · rintro ⟨h1, h2⟩
          refine ⟨eS.symm ⟨p.1, h1⟩, ?_⟩
          have hval : e (eS.symm ⟨p.1, h1⟩).1 = p.1 :=
            congrArg Subtype.val (eS.apply_symm_apply ⟨p.1, h1⟩)
          refine Prod.ext hval ?_
          rw [eS.apply_symm_apply, h2]
      · rw [List.map_map]
        exact (Finset.nodup_toList S.attach).map fun i₁ i₂ h => Subtype.ext (e.injective h)
    · simp only [lensOn, if_neg (mt hiff.mp hp), if_neg hp]
  change ((F.comap e).lensOn S).op (symMat t) = (F.lensOn Se).op (symMat t)
  rw [op_eq_op_submatrix eW hget hset]
  congr 1
  ext g g'
  simp only [Matrix.submatrix_apply, symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fintype.card_coe]
  have hcard : Se.card = S.card := Finset.card_map e
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv eS.permCongr _ _ fun σ => ?_
  have htw : twist t (eS.permCongr σ) = twist t σ := by
    cases t
    · rfl
    · simp only [twist_true, Equiv.Perm.sign_permCongr]
  rw [htw, wordMat_apply, wordMat_apply]
  congr 1
  refine if_congr ?_ rfl rfl
  constructor
  · intro h; funext j
    have := congrFun h (eS.symm j)
    simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_apply] using this
  · intro h; funext i
    have := congrFun h (eS i)
    simpa [eW, Equiv.arrowCongr_apply, Equiv.permCongr_apply] using this

/-- On two distinct registers the transposition is the register swap `TC.Regs.swapAt`. -/
theorem ofRegs_permAt_swap {L k : ℕ} (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) :
    (ofRegs ℛ).permAt {a, b}
        (Equiv.swap ⟨a, Finset.mem_insert_self a {b}⟩
          ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩) =
      ℛ.swapAt a b := by
  let ha : a ∈ ({a, b} : Finset (TC.Addr L)) := Finset.mem_insert_self a {b}
  let hb : b ∈ ({a, b} : Finset (TC.Addr L)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  let e : (({a, b} : Finset (TC.Addr L)) → TC.Dat k) ≃ TC.Dat k × TC.Dat k :=
    { toFun := fun g => (g ⟨a, ha⟩, g ⟨b, hb⟩)
      invFun := fun p i => if i.1 = a then p.1 else p.2
      left_inv := fun g => funext fun ⟨i, hi⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simp
        · simp [hab.symm]
      right_inv := fun ⟨v, w⟩ => Prod.ext (by simp) (by simp [hab.symm]) }
  have hget : ∀ ω, ((ℛ.lens a).pair (ℛ.lens b)).get ω =
      (((ofRegs ℛ).lensOn {a, b}).get ω).map e := by
    intro ω
    by_cases hp : ∀ i : ({a, b} : Finset (TC.Addr L)), (((ofRegs ℛ).lens i.1).get ω).isSome
    · have h1 : (ℛ.lens a).get ω = some (((ofRegs ℛ).lens a).get ω |>.get (hp ⟨a, ha⟩)) :=
        (Option.some_get (hp ⟨a, ha⟩)).symm
      have h2 : (ℛ.lens b).get ω = some (((ofRegs ℛ).lens b).get ω |>.get (hp ⟨b, hb⟩)) :=
        (Option.some_get (hp ⟨b, hb⟩)).symm
      change (((ℛ.lens a).get ω).bind fun v => ((ℛ.lens b).get ω).map fun w => (v, w)) =
        (if h : ∀ i : ({a, b} : Finset (TC.Addr L)), (((ofRegs ℛ).lens i.1).get ω).isSome then
          some fun i => (((ofRegs ℛ).lens i.1).get ω).get (h i)
        else none).map e
      rw [dif_pos hp, Option.map_some, h1, h2]
      rfl
    · change (((ℛ.lens a).get ω).bind fun v => ((ℛ.lens b).get ω).map fun w => (v, w)) =
        (if h : ∀ i : ({a, b} : Finset (TC.Addr L)), (((ofRegs ℛ).lens i.1).get ω).isSome then
          some fun i => (((ofRegs ℛ).lens i.1).get ω).get (h i)
        else none).map e
      rw [dif_neg hp, Option.map_none]
      push Not at hp
      obtain ⟨⟨i, hi⟩, hnone⟩ := hp
      have hnone' : (ℛ.lens i).get ω = none := Option.not_isSome_iff_eq_none.mp hnone
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hnone']
      · cases (ℛ.lens a).get ω <;> simp [hnone']
  have hset : ∀ ω g, ((ℛ.lens a).pair (ℛ.lens b)).set ω (e g) =
      ((ofRegs ℛ).lensOn {a, b}).set ω g := by
    intro ω g
    have hiff : ((ℛ.lens a).get ω).isSome ∧ ((ℛ.lens b).get ω).isSome ↔
        ∀ i : ({a, b} : Finset (TC.Addr L)), (((ofRegs ℛ).lens i.1).get ω).isSome := by
      constructor
      · rintro ⟨h1, h2⟩ ⟨i, hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      · intro h; exact ⟨h ⟨a, ha⟩, h ⟨b, hb⟩⟩
    by_cases hp : ∀ i : ({a, b} : Finset (TC.Addr L)), (((ofRegs ℛ).lens i.1).get ω).isSome
    · simp only [TC.Lens.pair, if_pos (hiff.mpr hp), lensOn, if_pos hp, e, Equiv.coe_fn_mk]
      have hperm : (({a, b} : Finset (TC.Addr L)).attach.toList.map
          fun i : ({a, b} : Finset (TC.Addr L)) => (i.1, g i)).Perm
          [(a, g ⟨a, ha⟩), (b, g ⟨b, hb⟩)] := by
        refine (List.perm_ext_iff_of_nodup
          ((nodup_map_fst_attach _ g).of_map Prod.fst) ?_).mpr fun p => ?_
        · simp [hab]
        · rw [mem_map_attach_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨hi, hp2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · left; exact Prod.ext rfl hp2
            · right; exact Prod.ext rfl hp2
          · rintro (rfl | rfl)
            · exact ⟨ha, rfl⟩
            · exact ⟨hb, rfl⟩
      rw [(ofRegs ℛ).writeOn_eq_foldWrite_of_perm _ _ _ ω hperm]
      rfl
    · simp only [TC.Lens.pair, if_neg (mt hiff.mp hp), lensOn, if_neg hp]
  unfold TC.Regs.swapAt TC.Regs.op2
  rw [op_eq_op_submatrix e hget hset, permAt]
  congr 1
  ext g g'
  rw [Matrix.submatrix_apply, LC.swapMatrix_apply, wordMat_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    have h1 := congrFun h ⟨a, ha⟩
    have h2 := congrFun h ⟨b, hb⟩
    change g (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ ⟨a, ha⟩) = g' ⟨a, ha⟩ at h1
    change g (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩) = g' ⟨b, hb⟩ at h2
    rw [Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_right] at h2
    exact ⟨h2, h1⟩
  · intro h
    funext ⟨i, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · subst hi
      change g (Equiv.swap ⟨i, ha⟩ ⟨b, hb⟩ ⟨i, ha⟩) = g' ⟨i, ha⟩
      rw [Equiv.swap_apply_left]; exact h.2
    · subst hi
      change g (Equiv.swap ⟨a, ha⟩ ⟨i, hb⟩ ⟨i, hb⟩) = g' ⟨i, hb⟩
      rw [Equiv.swap_apply_right]; exact h.1

end Ops

/-! ### The tensor-product sites -/

section Tensor

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- On the tensor sites, `permAt S σ` is the word permutation by `σ` extended by the identity. -/
theorem tensor_permAt (S : Finset ι) (σ : Equiv.Perm S) :
    (tensor ι V).permAt S σ = wordMat (Equiv.Perm.ofSubtype σ) := by
  have hfold : ∀ (l : List (ι × V)) (x : ι → V) (j : ι),
      (l.map Prod.fst).Nodup →
      (tensor ι V).foldWrite l x j =
        if h : ∃ v, (j, v) ∈ l then Classical.choose h else x j := by
    intro l x j hnd
    induction l with
    | nil => simp [foldWrite]
    | cons p t ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [foldWrite_cons]
      change Function.update ((tensor ι V).foldWrite t x) p.1 p.2 j = _
      by_cases hj : j = p.1
      · rw [hj, Function.update_self]
        have hex : ∃ v, (p.1, v) ∈ p :: t := ⟨p.2, List.mem_cons_self ..⟩
        rw [dif_pos hex]
        have hch : Classical.choose hex = p.2 := by
          have hm := Classical.choose_spec hex
          rcases List.mem_cons.mp hm with h1 | h2
          · exact (Prod.mk.inj h1).2
          · exact absurd (List.mem_map_of_mem (f := Prod.fst) h2) hnd.1
        rw [hch]
      · rw [Function.update_of_ne hj, ih hnd.2]
        by_cases ht : ∃ v, (j, v) ∈ t
        · have hc : ∃ v, (j, v) ∈ p :: t := let ⟨v, hv⟩ := ht; ⟨v, List.mem_cons_of_mem _ hv⟩
          rw [dif_pos ht, dif_pos hc]
          have hm := Classical.choose_spec hc
          have hmt : (j, Classical.choose hc) ∈ t :=
            (List.mem_cons.mp hm).resolve_left fun h => hj (Prod.mk.inj h).1
          have huniq : ∀ (r : List (ι × V)) (v₁ v₂ : V),
              (r.map Prod.fst).Nodup → (j, v₁) ∈ r → (j, v₂) ∈ r → v₁ = v₂ := by
            intro r v₁ v₂ hr hv₁ hv₂
            induction r with
            | nil => cases hv₁
            | cons q r ihr =>
              simp only [List.map_cons, List.nodup_cons] at hr
              rcases List.mem_cons.mp hv₁ with h1 | h1 <;> rcases List.mem_cons.mp hv₂ with h2 | h2
              · exact (Prod.mk.inj (h1.trans h2.symm)).2
              · exact absurd ((Prod.mk.inj h1).1 ▸ List.mem_map_of_mem (f := Prod.fst) h2) hr.1
              · exact absurd ((Prod.mk.inj h2).1 ▸ List.mem_map_of_mem (f := Prod.fst) h1) hr.1
              · exact ihr hr.2 h1 h2
          exact huniq t _ _ hnd.2 (Classical.choose_spec ht) hmt
        · have hnc : ¬ ∃ v, (j, v) ∈ p :: t := by
            rintro ⟨v, hv⟩
            rcases List.mem_cons.mp hv with h1 | h2
            · exact hj (Prod.mk.inj h1).1
            · exact ht ⟨v, h2⟩
          rw [dif_neg ht, dif_neg hnc]
  have hget : ∀ x : ι → V, ((tensor ι V).lensOn S).get x = some (fun i : S => x i.1) := by
    intro x
    rw [lensOn_get_eq_some_iff]
    intro i; rfl
  have hset : ∀ (x : ι → V) (g : S → V) (j : ι),
      ((tensor ι V).lensOn S).set x g j = if hj : j ∈ S then g ⟨j, hj⟩ else x j := by
    intro x g j
    have hpres : ∀ i : S, (((tensor ι V).lens i.1).get x).isSome := fun _ => rfl
    simp only [lensOn, if_pos hpres]
    rw [(tensor ι V).writeOn_eq_foldWrite, hfold _ x j (nodup_map_fst_attach S g)]
    by_cases hj : j ∈ S
    · have hex : ∃ v, (j, v) ∈ S.attach.toList.map (fun i : S => (i.1, g i)) :=
        ⟨g ⟨j, hj⟩, (mem_map_attach_iff S g _).mpr ⟨hj, rfl⟩⟩
      rw [dif_pos hex, dif_pos hj]
      exact ((mem_map_attach_iff S g _).mp (Classical.choose_spec hex)).2
    · have hnex : ¬ ∃ v, (j, v) ∈ S.attach.toList.map (fun i : S => (i.1, g i)) := by
        rintro ⟨v, hv⟩
        exact hj ((mem_map_attach_iff S g _).mp hv).1
      rw [dif_neg hnex, dif_neg hj]
  ext x y
  rw [permAt, TC.Lens.op_apply, wordMat_apply]
  cases hl : ((tensor ι V).lensOn S).link x y with
  | none =>
    rw [Option.elim_none]
    symm; refine if_neg fun hxy => ?_
    have : ((tensor ι V).lensOn S).link x y = some (fun i : S => x i.1, fun i : S => y i.1) := by
      rw [TC.Lens.link_eq_some_iff ((tensor ι V).lensOn_lawful S)]
      refine ⟨hget x, funext fun j => ?_⟩
      rw [hset]
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, ← hxy, Equiv.Perm.ofSubtype_apply_of_not_mem σ hj]
    rw [hl] at this; cases this
  | some p =>
    obtain ⟨p1, p2⟩ := p
    obtain ⟨h1, hset_eq⟩ := (TC.Lens.link_eq_some_iff ((tensor ι V).lensOn_lawful S)).mp hl
    have hp1 : p1 = fun i : S => x i.1 := Option.some.inj (h1.symm.trans (hget x))
    have hp2 : p2 = fun i : S => y i.1 := by
      have h2 := ((tensor ι V).lensOn_lawful S).get_set x p2
      rw [hset_eq, hget y, h1, Option.map_some, Option.some.injEq] at h2
      exact h2.symm
    have hoff : ∀ j ∉ S, x j = y j := by
      intro j hj
      have := congrFun hset_eq j
      rwa [hset, dif_neg hj] at this
    subst hp1 hp2
    rw [Option.elim_some, wordMat_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext j
      by_cases hj : j ∈ S
      · change x (Equiv.Perm.ofSubtype σ j) = y j
        rw [Equiv.Perm.ofSubtype_apply_of_mem σ hj]
        exact congrFun h ⟨j, hj⟩
      · change x (Equiv.Perm.ofSubtype σ j) = y j
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hj]
        exact hoff j hj
    · intro h; funext ⟨j, hj⟩
      have := congrFun h j
      simpa [Equiv.Perm.ofSubtype_apply_of_mem σ hj] using this

/-- On the tensor sites, `symProjAt t S` is `Π_S ⊗ I`. -/
theorem tensor_symProjAt (t : Bool) (S : Finset ι) :
    (tensor ι V).symProjAt t S =
      ((S.card.factorial : ℕ) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm S, twist t σ • wordMat (Equiv.Perm.ofSubtype σ) := by
  rw [symProjAt_eq_sum]
  simp only [tensor_permAt]

/-- On the tensor sites, the (anti)symmetrizer of all sites is `symMat`. -/
theorem tensor_symProjAt_univ (t : Bool) :
    (tensor ι V).symProjAt t Finset.univ = symMat t := by
  rw [tensor_symProjAt, Finset.card_univ, symMat]
  congr 1
  let e : Equiv.Perm (Finset.univ : Finset ι) ≃ Equiv.Perm ι :=
    { toFun := Equiv.Perm.ofSubtype
      invFun := fun τ => τ.subtypePerm (by simp)
      left_inv := fun σ => Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by simp)
      right_inv := fun τ => Equiv.ext fun i => by
        simp [Equiv.Perm.ofSubtype_apply_of_mem _ (Finset.mem_univ i)] }
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have htw : twist t (e σ) = twist t σ := by
    cases t
    · rfl
    · simp only [twist_true, e, Equiv.coe_fn_mk, Equiv.Perm.sign_ofSubtype]
  rw [htw]
  rfl

end Tensor

end SiteFamily

end

end Indefinite.LApp
