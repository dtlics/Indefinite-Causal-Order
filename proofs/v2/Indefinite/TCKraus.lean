import Indefinite.TCBase

/-!
# Tier C shared layer: Kraus calculus (`TCKraus`)

Master plan Tier C outline, Part 5.1, row `TCKraus`: "`ofKraus` composition and
reindexing (`ofKraus_comp_ofKraus`); junk-dependent Kraus bijections; `krausOf V`; isometry ↔
complete family; `prod` with the identity", together with Part 3.3 (channels are Kraus families
over finite index types in `Type`; the carriers `TC.Protocol` and `TC.EnvBox` are built on this
file).  The detailed sources are upper-bound outline, Part 5.2, module 5 (`UBKrausCalc`) and
the generic tool G9 of Part 2.0, and lower-bound outline, §5.2, entry `LCBell` (`krausOf`).
Consumers: `TCDiamondOps`, `TCProtocol`, `TCGramBox`, `LCSwitchBridge`, `UBBatchSlots`,
`UBProjection`, `UBRegisters`.

The paper uses this calculus without comment.  The switch is defined by its Kraus operators
`S_ij = |0⟩⟨0| ⊗ B_j A_i + |1⟩⟨1| ⊗ A_i B_j` (Section 1, `intro.tex`, `eq:switch`).  A box is
the Stinespring isometry `V_C` of one call (Section 4, `ports.tex`; Appendix G, `decoder.tex`,
label `app:ports`), and in the proof of the three-batch theorem (`thm:ub-three-batch`) the
environments are permuted "by the saved index", an operation on discarded registers common to
both routes (Appendix G).  Formally this is a reindexing of the circuit's Kraus family by a
bijection of index sets that depends on the junk register (UB plan, D-e and FLAG-8):
`junkEquiv`, `pickEquiv` and `ofKraus_equiv` below.

## Conventions (binding for all consumers)

* A Kraus family is `K : κ → Matrix b a ℂ` over a finite index type `κ`.  Its map is QIT's
  `MatrixMap.ofKraus K : X ↦ ∑ k, K k * X * (K k)ᴴ` (`ofKraus_apply`); the family is *complete*
  if `∑ k, (K k)ᴴ * K k = 1`.  Channels built from complete families are ICO's
  `krausChannel K hK` (index, input and output in `Type`, as for the frozen `fullSwitchChannel`
  and `batch`); its `.map` is `ofKraus K` by `rfl` (`krausChannel_map`).  Every channel has a
  complete family: QIT's `Channel.kraus` with `Channel.map_eq_ofKraus` and
  `kraus_complete_of_channel`.
* An operator with an environment register is `V : Matrix (b × E) a ℂ`: the output first, the
  environment second, as in QIT's `MatrixMap.krausStinespringMatrix`.  `krausOf V e` is the slice
  `(1 ⊗ ⟨e|) V` and `stine K = ∑ₑ K e ⊗ |e⟩` is the Stinespring matrix of a family; they are
  mutually inverse by `rfl`.  `Vᴴ V = ∑ₑ (krausOf V e)ᴴ (krausOf V e)`, so `V` is an isometry iff
  its slices form a complete family (`krausOf_complete_iff`, `stine_isometry_iff`).
* `Ψ.comp Φ` applies `Φ` first.  Its Kraus family is indexed by `κ × ι`, the index of the channel
  applied first written first: `(k, i) ↦ L i * K k` (`comp_map_ofKraus`, QIT's
  `ofKraus_comp_ofKraus`).  `comp_krausChannel_map` is the same statement in the UB plan's order
  `(i, k) ↦ L i * K k`.
* Isometries are channels by `isoChannel V hV` (one Kraus operator, index `Unit`); "isometry then
  partial trace over the junk `Z`" is `dilChannel V hV`, whose Kraus family is `krausOf V`.

## Contents

* Slices and Stinespring matrices: `krausOf`, `stine`, `krausOf_stine`, `stine_krausOf`,
  `conjTranspose_stine_mul_stine`, `sum_krausOf_conjTranspose_mul`, `stine_isometry_iff`,
  `krausOf_complete_iff`, `stine_isometry`, `krausOf_complete`; slices of products `krausOf_mul`,
  `krausOf_kron_one_mul`, `stine_mul_slice`.
* Kraus maps: `ofKraus_apply`, `ofKraus_krausOf_apply` (dilation = partial trace),
  `ofKraus_equiv` (reindexing the Kraus index), `ofKraus_comp_ofKraus'`, `ofKraus_reindex`
  (relabelling input and output), `ofKraus_mix` (unitary freedom), `ofKraus_sum_elim`,
  `ofKraus_zero_family`, `ofKraus_sum_elim_zero`, `ofKraus_zero_sum_elim` (zero padding),
  `kron_ofKraus`.
* Completeness and isometries: `iso_mul`, `iso_kron_one`, `isometry_of_mem_unitaryGroup`,
  `kraus_comp_complete`, `kraus_mul_iso_complete`, `iso_mul_kraus_complete`,
  `complete_comp_equiv`, `kraus_complete_reindex`.
* Junk-dependent Kraus bijections: `junkEquiv`, `ofKraus_junkEquiv`, `pickEquiv`.
* Channels: `channel_comp_map`, `channel_prod_map`, `channel_comp_assoc`, `idChannel_map_apply`,
  `comp_idChannel`, `idChannel_comp`, `kraus_complete_of_map`, `kraus_complete_of_channel`,
  `comp_map_ofKraus`, `prod_map_ofKraus`, `prod_id_map_ofKraus`, `id_prod_map_ofKraus`,
  `prod_id_map_conj_reference`, `nonempty_of_channel`, `diamond_congr`.
* Kraus channels (in `Type`): `krausChannel_map`, `krausChannel_congr`, `eq_krausChannel`,
  `krausChannel_equiv`, `krausChannel_comp_krausChannel`, `comp_krausChannel_map`,
  `krausChannel_prod_id`, `oracleChannel_map`; `isoChannel` with `isoChannel_map`,
  `isoChannel_apply`, `isoChannel_congr`, `isoChannel_one`, `isoChannel_eq_isometryChannel`,
  `comp_isoChannel_map`, `isoChannel_comp_map`, `krausChannel_comp_isoChannel`,
  `isoChannel_comp_krausChannel`, `isoChannel_comp_isoChannel`, `isoChannel_prod_id`; `dilChannel`
  with `dilChannel_map`, `dilChannel_apply`, `krausChannel_eq_dilChannel`.

Not here (owned by later modules, so that names never clash): `prod_comp_id`,
`diamond_postcompose_le`, `fullSwitch_relabel` and the unitary invariance of the diamond distance
(`TCDiamondOps`); the projection lemma (`UBProjection`); `conjMap` and the Gram form
(`TCGramBox`).
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.TC
noncomputable section

/-! ### Slices of an operator with an environment, and Stinespring matrices -/

section Stinespring

variable {a b c E : Type*}

/-- The slice `(1 ⊗ ⟨e|) V` of an operator `V : a → b ⊗ E` (LC plan: the Kraus operators of the
box isometry `V`, `krausOf V e = fun x y => V (x, e) y`). -/
def krausOf (V : Matrix (b × E) a ℂ) (e : E) : Matrix b a ℂ :=
  Matrix.of fun x y => V (x, e) y

@[simp] theorem krausOf_apply (V : Matrix (b × E) a ℂ) (e : E) (x : b) (y : a) :
    krausOf V e x y = V (x, e) y :=
  rfl

/-- The Stinespring matrix `∑ₑ K e ⊗ |e⟩` of a Kraus family, environment second (UB plan:
`stine`; QIT: `MatrixMap.krausStinespringMatrix`). -/
def stine (K : E → Matrix b a ℂ) : Matrix (b × E) a ℂ :=
  Matrix.of fun p x => K p.2 p.1 x

@[simp] theorem stine_apply (K : E → Matrix b a ℂ) (p : b × E) (x : a) :
    stine K p x = K p.2 p.1 x :=
  rfl

@[simp] theorem krausOf_stine (K : E → Matrix b a ℂ) : krausOf (stine K) = K :=
  rfl

@[simp] theorem stine_krausOf (V : Matrix (b × E) a ℂ) : stine (krausOf V) = V :=
  rfl

theorem stine_eq_krausStinespringMatrix [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype E] [DecidableEq E] (K : E → Matrix b a ℂ) :
    stine K = MatrixMap.krausStinespringMatrix K :=
  rfl

/-- Gram form of Stinespring matrices: `(stine K)ᴴ (stine L) = ∑ₑ (K e)ᴴ (L e)`. -/
theorem conjTranspose_stine_mul_stine [Fintype b] [Fintype E] (K L : E → Matrix b a ℂ) :
    (stine K)ᴴ * stine L = ∑ e, (K e)ᴴ * L e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stine_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Gram form of slices: `∑ₑ (krausOf V e)ᴴ (krausOf W e) = Vᴴ W`. -/
theorem sum_krausOf_conjTranspose_mul [Fintype b] [Fintype E] (V W : Matrix (b × E) a ℂ) :
    ∑ e, (krausOf V e)ᴴ * krausOf W e = Vᴴ * W :=
  (conjTranspose_stine_mul_stine (krausOf V) (krausOf W)).symm

/-- Isometry ↔ complete family, for Stinespring matrices. -/
theorem stine_isometry_iff [DecidableEq a] [Fintype b] [Fintype E] (K : E → Matrix b a ℂ) :
    (stine K)ᴴ * stine K = 1 ↔ ∑ e, (K e)ᴴ * K e = 1 := by
  rw [conjTranspose_stine_mul_stine]

/-- Isometry ↔ complete family, for slices. -/
theorem krausOf_complete_iff [DecidableEq a] [Fintype b] [Fintype E] (V : Matrix (b × E) a ℂ) :
    ∑ e, (krausOf V e)ᴴ * krausOf V e = 1 ↔ Vᴴ * V = 1 := by
  rw [sum_krausOf_conjTranspose_mul]

theorem stine_isometry [DecidableEq a] [Fintype b] [Fintype E] {K : E → Matrix b a ℂ}
    (hK : ∑ e, (K e)ᴴ * K e = 1) : (stine K)ᴴ * stine K = 1 :=
  (stine_isometry_iff K).2 hK

/-- The slices of an isometry form a complete Kraus family (LC: completeness of `krausOf (VA θ)`
is `isoA θ`). -/
theorem krausOf_complete [DecidableEq a] [Fintype b] [Fintype E] {V : Matrix (b × E) a ℂ}
    (hV : Vᴴ * V = 1) : ∑ e, (krausOf V e)ᴴ * krausOf V e = 1 :=
  (krausOf_complete_iff V).2 hV

/-- Slices of a product: `(1 ⊗ ⟨e|)(W V) = ((1 ⊗ ⟨e|) W) V`. -/
theorem krausOf_mul [Fintype c] (W : Matrix (b × E) c ℂ) (V : Matrix c a ℂ) (e : E) :
    krausOf (W * V) e = krausOf W e * V := by
  ext x y
  simp [Matrix.mul_apply]

/-- Slices of a stacked product: `(1 ⊗ ⟨k|)((W ⊗ 1_κ) V) = W ((1 ⊗ ⟨k|) V)`.  With
`krausOf_mul` this computes the slices of a product of lifted Stinespring matrices
(`stine_mul_slice`). -/
theorem krausOf_kron_one_mul {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype c]
    (W : Matrix b c ℂ) (V : Matrix (c × κ) a ℂ) (k : κ) :
    krausOf ((W ⊗ₖ (1 : Matrix κ κ ℂ)) * V) k = W * krausOf V k := by
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

/-- The slices of the composite Stinespring matrix `(stine L ⊗ 1_κ) (stine K)` are the products
`L i * K k` (UB plan: `stine_mul_slice`, "slices of products of Stinespring matrices"). -/
theorem stine_mul_slice {ι κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype b]
    (L : ι → Matrix c b ℂ) (K : κ → Matrix b a ℂ) (i : ι) (k : κ) :
    krausOf (krausOf ((stine L ⊗ₖ (1 : Matrix κ κ ℂ)) * stine K) k) i = L i * K k := by
  rw [krausOf_kron_one_mul, krausOf_mul, krausOf_stine, krausOf_stine]

end Stinespring

/-! ### Kraus maps -/

section KrausMaps

variable {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

/-- `ofKraus K X = ∑ₖ K k X (K k)ᴴ`, by definition. -/
theorem ofKraus_apply {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (X : CMatrix a) :
    MatrixMap.ofKraus K X = ∑ k, K k * X * (K k)ᴴ :=
  rfl

/-- The Kraus map of the slices of `V` is "apply `V`, then trace out the environment". -/
theorem ofKraus_krausOf_apply {E : Type*} [Fintype E] (V : Matrix (b × E) a ℂ) (X : CMatrix a) :
    MatrixMap.ofKraus (krausOf V) X = QIT.partialTraceB (V * X * Vᴴ) := by
  ext y y'
  simp only [ofKraus_apply, Matrix.sum_apply, QIT.partialTraceB, Matrix.mul_apply, krausOf_apply,
    Matrix.conjTranspose_apply]

/-- Reindexing a Kraus family by a bijection of index sets does not change its map (UB plan:
`ofKraus_equiv`, stated there with `K ∘ e`, which is the same term). -/
theorem ofKraus_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι) (K : ι → Matrix b a ℂ) :
    MatrixMap.ofKraus (fun k => K (e k)) = MatrixMap.ofKraus K := by
  apply LinearMap.ext
  intro X
  rw [ofKraus_apply, ofKraus_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Composition of Kraus maps with the index of the map applied *last* written first (the UB
plan's order; QIT's `MatrixMap.ofKraus_comp_ofKraus` writes the index applied first first). -/
theorem ofKraus_comp_ofKraus' {κ ι : Type*} [Fintype κ] [Fintype ι] (L : ι → Matrix c b ℂ)
    (K : κ → Matrix b a ℂ) :
    (MatrixMap.ofKraus L).comp (MatrixMap.ofKraus K) =
      MatrixMap.ofKraus (fun p : ι × κ => L p.1 * K p.2) := by
  rw [MatrixMap.ofKraus_comp_ofKraus]
  exact ofKraus_equiv (Equiv.prodComm κ ι) (fun p : ι × κ => L p.1 * K p.2)

/-- Relabelling the input and output spaces of a Kraus map (naturality in `Matrix.reindex`). -/
theorem ofKraus_reindex {a' b' κ : Type*} [Fintype a'] [DecidableEq a'] [Fintype b']
    [DecidableEq b'] [Fintype κ] (eb : b ≃ b') (ea : a ≃ a') (K : κ → Matrix b a ℂ)
    (X : CMatrix a) :
    MatrixMap.ofKraus (fun k => Matrix.reindex eb ea (K k)) (Matrix.reindex ea ea X) =
      Matrix.reindex eb eb (MatrixMap.ofKraus K X) := by
  rw [ofKraus_apply, ofKraus_apply]
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

/-- Unitary freedom of Kraus families: mixing a family by an isometry `U` from `κ` to `ι`
(`Uᴴ U = 1`; zero padding is the case of a coordinate embedding) does not change its map.  This is
the paper's remark that "a change of Kraus operators mixes the `S_ij` unitarily after zero
padding" (Section 1). -/
theorem ofKraus_mix {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (U : Matrix ι κ ℂ)
    (hU : Uᴴ * U = 1) (K : κ → Matrix b a ℂ) :
    MatrixMap.ofKraus (fun i => ∑ k, U i k • K k) = MatrixMap.ofKraus K := by
  apply LinearMap.ext
  intro X
  rw [ofKraus_apply, ofKraus_apply]
  -- `∑ᵢ U i k * conj (U i k') = (Uᴴ U) k' k = δ_{k' k}`
  have hdelta : ∀ k k' : κ, ∑ i, U i k * star (U i k') = (1 : Matrix κ κ ℂ) k' k := by
    intro k k'
    rw [← hU, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  -- expand each mixed term into the double sum `∑ₖ ∑ₖ' U i k conj(U i k') K k X (K k')ᴴ`
  have hexp : ∀ i, (∑ k, U i k • K k) * X * (∑ k, U i k • K k)ᴴ =
      ∑ k, ∑ k', (U i k * star (U i k')) • (K k * X * (K k')ᴴ) := by
    intro i
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc ∑ i, (∑ k, U i k • K k) * X * (∑ k, U i k • K k)ᴴ
      = ∑ i, ∑ k, ∑ k', (U i k * star (U i k')) • (K k * X * (K k')ᴴ) :=
        Finset.sum_congr rfl fun i _ => hexp i
    _ = ∑ k, ∑ k', (∑ i, U i k * star (U i k')) • (K k * X * (K k')ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ k, K k * X * (K k)ᴴ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_eq_single k]
        · rw [hdelta, Matrix.one_apply_eq, one_smul]
        · intro k' hk'
          rw [hdelta, Matrix.one_apply_ne hk', zero_smul]

/-- Zero padding of the Kraus index: the map of a family on `κ ⊕ ι` is the sum of the maps. -/
theorem ofKraus_sum_elim {κ ι : Type*} [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ)
    (L : ι → Matrix b a ℂ) :
    MatrixMap.ofKraus (Sum.elim K L) = MatrixMap.ofKraus K + MatrixMap.ofKraus L := by
  apply LinearMap.ext
  intro X
  simp [ofKraus_apply, Fintype.sum_sum_type]

theorem ofKraus_zero_family {κ : Type*} [Fintype κ] :
    MatrixMap.ofKraus (fun _ : κ => (0 : Matrix b a ℂ)) = 0 := by
  apply LinearMap.ext
  intro X
  simp [ofKraus_apply]

@[simp] theorem ofKraus_sum_elim_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    (K : κ → Matrix b a ℂ) :
    MatrixMap.ofKraus (Sum.elim K (fun _ : ι => (0 : Matrix b a ℂ))) = MatrixMap.ofKraus K := by
  rw [ofKraus_sum_elim, ofKraus_zero_family, add_zero]

@[simp] theorem ofKraus_zero_sum_elim {κ ι : Type*} [Fintype κ] [Fintype ι]
    (L : ι → Matrix b a ℂ) :
    MatrixMap.ofKraus (Sum.elim (fun _ : κ => (0 : Matrix b a ℂ)) L) = MatrixMap.ofKraus L := by
  rw [ofKraus_sum_elim, ofKraus_zero_family, zero_add]

/-- The Kraus map of a product family acts factorwise on Kronecker products (QIT:
`ofKraus_kronecker_apply`, in a module not imported here). -/
private theorem ofKraus_prod_kronecker {a' b' κ ι : Type*} [Fintype a'] [DecidableEq a']
    [Fintype b'] [DecidableEq b'] [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ)
    (L : ι → Matrix b' a' ℂ) (X : CMatrix a) (Y : CMatrix a') :
    MatrixMap.ofKraus (fun p : κ × ι => K p.1 ⊗ₖ L p.2) (Matrix.kronecker X Y) =
      Matrix.kronecker (MatrixMap.ofKraus K X) (MatrixMap.ofKraus L Y) := by
  show MatrixMap.ofKraus (fun p : κ × ι => K p.1 ⊗ₖ L p.2) (X ⊗ₖ Y) =
      MatrixMap.ofKraus K X ⊗ₖ MatrixMap.ofKraus L Y
  rw [ofKraus_apply, ofKraus_apply, ofKraus_apply]
  have hterm : ∀ p : κ × ι, K p.1 ⊗ₖ L p.2 * (X ⊗ₖ Y) * (K p.1 ⊗ₖ L p.2)ᴴ =
      (K p.1 * X * (K p.1)ᴴ) ⊗ₖ (L p.2 * Y * (L p.2)ᴴ) := by
    intro p
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  calc ∑ p : κ × ι, K p.1 ⊗ₖ L p.2 * (X ⊗ₖ Y) * (K p.1 ⊗ₖ L p.2)ᴴ
      = ∑ p : κ × ι, (K p.1 * X * (K p.1)ᴴ) ⊗ₖ (L p.2 * Y * (L p.2)ᴴ) :=
        Finset.sum_congr rfl fun p _ => hterm p
    _ = (∑ k, K k * X * (K k)ᴴ) ⊗ₖ (∑ l, L l * Y * (L l)ᴴ) := by
        ext ⟨x, x'⟩ ⟨y, y'⟩
        simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul_sum,
          Fintype.sum_prod_type]

/-- The tensor product of two Kraus maps is the Kraus map of the Kronecker products.  (QIT has
this as `MatrixMap.kron_ofKraus_eq_ofKraus_krausProduct` in
`QIT.Coding.EntanglementAssisted.Renyi.Sandwiched.CBNorm.Complement`, not imported here; its proof
through `MatrixMap.map_eq_sum_single` and `MatrixMap.kron_apply_kronecker` transfers.) -/
theorem kron_ofKraus {a' b' κ ι : Type*} [Fintype a'] [DecidableEq a'] [Fintype b']
    [DecidableEq b'] [Fintype κ] [Fintype ι] (K : κ → Matrix b a ℂ) (L : ι → Matrix b' a' ℂ) :
    MatrixMap.kron (MatrixMap.ofKraus K) (MatrixMap.ofKraus L) =
      MatrixMap.ofKraus (fun p : κ × ι => K p.1 ⊗ₖ L p.2) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single (MatrixMap.kron (MatrixMap.ofKraus K) (MatrixMap.ofKraus L)) X,
    MatrixMap.map_eq_sum_single (MatrixMap.ofKraus (fun p : κ × ι => K p.1 ⊗ₖ L p.2)) X]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, j⟩ -
  refine Finset.sum_congr rfl ?_
  rintro ⟨i', j'⟩ -
  congr 1
  rw [QIT.single_prod_eq_kronecker_single i i' j j', MatrixMap.kron_apply_kronecker]
  exact (ofKraus_prod_kronecker K L _ _).symm

end KrausMaps

/-! ### Completeness and isometries -/

section Completeness

variable {a b c : Type*}

/-- Isometries compose. -/
theorem iso_mul [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b] {W : Matrix c b ℂ}
    {V : Matrix b a ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) : (W * V)ᴴ * (W * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hV]

/-- `V ⊗ 1` is an isometry if `V` is. -/
theorem iso_kron_one [Fintype b] [DecidableEq a] {r : Type*} [Fintype r] [DecidableEq r]
    {V : Matrix b a ℂ} (hV : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : CMatrix r))ᴴ * (V ⊗ₖ (1 : CMatrix r)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- A unitary is an isometry (for `isoChannel` of the unitary steps of a protocol). -/
theorem isometry_of_mem_unitaryGroup [Fintype a] [DecidableEq a] {U : CMatrix a}
    (hU : U ∈ Matrix.unitaryGroup a ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- The Kraus family of a composition is complete (index of the family applied first first). -/
theorem kraus_comp_complete [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {κ ι : Type*} [Fintype κ] [Fintype ι] {K : κ → Matrix b a ℂ} {L : ι → Matrix c b ℂ}
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∑ i, (L i)ᴴ * L i = 1) :
    ∑ p : κ × ι, (L p.2 * K p.1)ᴴ * (L p.2 * K p.1) = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ k, ∑ i, (L i * K k)ᴴ * (L i * K k)
      = ∑ k, (K k)ᴴ * (∑ i, (L i)ᴴ * L i) * K k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL]; simpa using hK

/-- A complete family after an isometry is complete. -/
theorem kraus_mul_iso_complete [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {κ : Type*} [Fintype κ] {K : κ → Matrix c b ℂ} {V : Matrix b a ℂ}
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hV : Vᴴ * V = 1) : ∑ k, (K k * V)ᴴ * (K k * V) = 1 := by
  calc ∑ k, (K k * V)ᴴ * (K k * V) = Vᴴ * (∑ k, (K k)ᴴ * K k) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hK, Matrix.mul_one, hV]

/-- An isometry after a complete family gives a complete family. -/
theorem iso_mul_kraus_complete [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {κ : Type*} [Fintype κ] {W : Matrix c b ℂ} {K : κ → Matrix b a ℂ}
    (hW : Wᴴ * W = 1) (hK : ∑ k, (K k)ᴴ * K k = 1) : ∑ k, (W * K k)ᴴ * (W * K k) = 1 := by
  calc ∑ k, (W * K k)ᴴ * (W * K k) = ∑ k, (K k)ᴴ * K k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW,
          Matrix.one_mul]
    _ = 1 := hK

/-- Completeness is invariant under reindexing the Kraus index. -/
theorem complete_comp_equiv [Fintype b] [DecidableEq a] {κ ι : Type*} [Fintype κ] [Fintype ι]
    (e : κ ≃ ι) {K : ι → Matrix b a ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ k, (K (e k))ᴴ * K (e k) = 1 := by
  rw [← hK]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Completeness is invariant under relabelling the input and output spaces. -/
theorem kraus_complete_reindex [Fintype b] [DecidableEq a] {a' b' κ : Type*} [DecidableEq a']
    [Fintype b'] [Fintype κ] (eb : b ≃ b') (ea : a ≃ a') {K : κ → Matrix b a ℂ}
    (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (Matrix.reindex eb ea (K k))ᴴ * Matrix.reindex eb ea (K k) = 1 := by
  have h : ∀ k, (Matrix.reindex eb ea (K k))ᴴ * Matrix.reindex eb ea (K k) =
      ((K k)ᴴ * K k).submatrix ea.symm ea.symm := by
    intro k
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext i j
  have hij := congrFun (congrFun hK (ea.symm i)) (ea.symm j)
  simp only [Matrix.sum_apply] at hij
  simp only [h, Matrix.sum_apply, Matrix.submatrix_apply, hij, Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

end Completeness

/-! ### Junk-dependent Kraus bijections

"Permute the environments by the saved index" (Appendix G): the Kraus family of a circuit is
reindexed by a bijection of Kraus indices that depends on a discarded (junk) register.  Since the
junk is kept in the index, the map is a bijection; `ofKraus_equiv` then leaves the channel
unchanged.  `pickEquiv s` takes out the coordinate `s` of a tuple of environments; its position
`s` may depend on the junk (UB plan §2.9 (K): `e (i₁, j, i₂, ξ)` picks `j (sB ξ)` and
`i₂ (sA ξ)`; §2.1: `Perm (z, e) := (z, e (s z), removeNth (s z) e)`).  `junkEquiv` keeps the
junk last; with the junk first, Mathlib's `Equiv.prodShear (Equiv.refl Z) e` is the same
construction. -/

section JunkEquiv

/-- `(α, z) ↦ (e z α, z)`: a bijection of the first index that depends on the junk `z`. -/
def junkEquiv {Z α β : Type*} (e : Z → α ≃ β) : α × Z ≃ β × Z where
  toFun p := (e p.2 p.1, p.2)
  invFun p := ((e p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem junkEquiv_apply {Z α β : Type*} (e : Z → α ≃ β) (p : α × Z) :
    junkEquiv e p = (e p.2 p.1, p.2) :=
  rfl

@[simp] theorem junkEquiv_symm_apply {Z α β : Type*} (e : Z → α ≃ β) (p : β × Z) :
    (junkEquiv e).symm p = ((e p.2).symm p.1, p.2) :=
  rfl

/-- Reindexing a Kraus family by a junk-dependent bijection leaves its map unchanged. -/
theorem ofKraus_junkEquiv {a b Z α β : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype Z] [Fintype α] [Fintype β] (e : Z → α ≃ β)
    (K : β × Z → Matrix b a ℂ) :
    MatrixMap.ofKraus (fun p : α × Z => K (e p.2 p.1, p.2)) = MatrixMap.ofKraus K :=
  ofKraus_equiv (junkEquiv e) K

/-- Take the coordinate `s` out of a tuple: `(Fin (k+1) → I) ≃ I × (Fin k → I)`
(`Fin.insertNthEquiv`, reversed). -/
def pickEquiv {I : Type*} {k : ℕ} (s : Fin (k + 1)) : (Fin (k + 1) → I) ≃ I × (Fin k → I) :=
  (Fin.insertNthEquiv (fun _ => I) s).symm

@[simp] theorem pickEquiv_apply {I : Type*} {k : ℕ} (s : Fin (k + 1)) (f : Fin (k + 1) → I) :
    pickEquiv s f = (f s, fun i => f (s.succAbove i)) :=
  rfl

@[simp] theorem pickEquiv_symm_apply {I : Type*} {k : ℕ} (s : Fin (k + 1))
    (p : I × (Fin k → I)) :
    (pickEquiv s).symm p = Fin.insertNth (α := fun _ => I) s p.1 p.2 :=
  rfl

end JunkEquiv

/-! ### Channels and their Kraus families -/

section ChannelMaps

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem channel_comp_map (Ψ : Channel b c) (Φ : Channel a b) :
    (Ψ.comp Φ).map = Ψ.map.comp Φ.map :=
  rfl

theorem channel_prod_map (Φ : Channel a b) (Ψ : Channel c d) :
    (Φ.prod Ψ).map = MatrixMap.kron Φ.map Ψ.map :=
  rfl

theorem channel_comp_assoc (Θ : Channel c d) (Ψ : Channel b c) (Φ : Channel a b) :
    (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  channel_ext rfl

@[simp] theorem idChannel_map_apply (X : CMatrix a) : (Channel.idChannel a).map X = X := by
  show MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix a)) X = X
  simp [ofKraus_apply]

theorem comp_idChannel (Φ : Channel a b) : Φ.comp (Channel.idChannel a) = Φ :=
  channel_ext (LinearMap.ext fun X => by
    rw [channel_comp_map, LinearMap.comp_apply, idChannel_map_apply])

theorem idChannel_comp (Φ : Channel a b) : (Channel.idChannel b).comp Φ = Φ :=
  channel_ext (LinearMap.ext fun X => by
    rw [channel_comp_map, LinearMap.comp_apply, idChannel_map_apply])

/-- A Kraus family of a channel is complete (trace preservation). -/
theorem kraus_complete_of_map {κ : Type*} [Fintype κ] {Φ : Channel a b} {K : κ → Matrix b a ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) : ∑ k, (K k)ᴴ * K k = 1 := by
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hΦ]
    exact Φ.tracePreserving
  have h := MatrixMap.krausAdjoint_one_of_tracePreserving K hTP
  rw [MatrixMap.krausAdjoint] at h
  simpa only [Matrix.mul_one] using h

/-- QIT's chosen Kraus family `Φ.kraus` (index `a × b`) is complete. -/
theorem kraus_complete_of_channel (Φ : Channel a b) : ∑ k, (Φ.kraus k)ᴴ * Φ.kraus k = 1 :=
  kraus_complete_of_map Φ.map_eq_ofKraus

/-- Kraus family of a composition: `Ψ.comp Φ` applies `Φ` (family `K`) first, and its family is
`(k, i) ↦ L i * K k`. -/
theorem comp_map_ofKraus {κ ι : Type*} [Fintype κ] [Fintype ι] {Φ : Channel a b}
    {Ψ : Channel b c} {K : κ → Matrix b a ℂ} {L : ι → Matrix c b ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (hΨ : Ψ.map = MatrixMap.ofKraus L) :
    (Ψ.comp Φ).map = MatrixMap.ofKraus (fun p : κ × ι => L p.2 * K p.1) := by
  rw [channel_comp_map, hΦ, hΨ, MatrixMap.ofKraus_comp_ofKraus]

/-- Kraus family of a tensor product of channels. -/
theorem prod_map_ofKraus {κ ι : Type*} [Fintype κ] [Fintype ι] {Φ : Channel a b}
    {Ψ : Channel c d} {K : κ → Matrix b a ℂ} {L : ι → Matrix d c ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (hΨ : Ψ.map = MatrixMap.ofKraus L) :
    (Φ.prod Ψ).map = MatrixMap.ofKraus (fun p : κ × ι => K p.1 ⊗ₖ L p.2) := by
  rw [channel_prod_map, hΦ, hΨ, kron_ofKraus]

/-- `Φ ⊗ id_r` has the Kraus family `K k ⊗ 1` (the reference systems of the diamond distance,
of the purification in `LCPurified`, and of the projection lemma in `UBProjection`). -/
theorem prod_id_map_ofKraus (r : Type*) [Fintype r] [DecidableEq r] {κ : Type*} [Fintype κ]
    {Φ : Channel a b} {K : κ → Matrix b a ℂ} (hΦ : Φ.map = MatrixMap.ofKraus K) :
    (Φ.prod (Channel.idChannel r)).map =
      MatrixMap.ofKraus (fun k => K k ⊗ₖ (1 : CMatrix r)) := by
  rw [prod_map_ofKraus hΦ
    (rfl : (Channel.idChannel r).map = MatrixMap.ofKraus fun _ : Unit => (1 : CMatrix r))]
  exact (ofKraus_equiv (Equiv.prodPUnit κ).symm
    (fun p : κ × Unit => K p.1 ⊗ₖ (1 : CMatrix r))).symm

/-- `id_r ⊗ Φ` has the Kraus family `1 ⊗ K k`. -/
theorem id_prod_map_ofKraus (r : Type*) [Fintype r] [DecidableEq r] {κ : Type*} [Fintype κ]
    {Φ : Channel a b} {K : κ → Matrix b a ℂ} (hΦ : Φ.map = MatrixMap.ofKraus K) :
    ((Channel.idChannel r).prod Φ).map =
      MatrixMap.ofKraus (fun k => (1 : CMatrix r) ⊗ₖ K k) := by
  rw [prod_map_ofKraus
    (rfl : (Channel.idChannel r).map = MatrixMap.ofKraus fun _ : Unit => (1 : CMatrix r)) hΦ]
  exact (ofKraus_equiv (Equiv.punitProd κ).symm
    (fun p : Unit × κ => (1 : CMatrix r) ⊗ₖ K p.2)).symm

/-- `Φ ⊗ id` commutes with every operator `W` on the reference (not necessarily an isometry):
`(Φ ⊗ id_{r'})((1 ⊗ W) X (1 ⊗ W)ᴴ) = (1 ⊗ W) (Φ ⊗ id_r)(X) (1 ⊗ W)ᴴ`.  This moves a reference
embedding through a channel (`TCDiamondOps`, `td_le_diamond_of_embedding`). -/
theorem prod_id_map_conj_reference {r r' : Type*} [Fintype r] [DecidableEq r] [Fintype r']
    [DecidableEq r'] (Φ : Channel a b) (W : Matrix r' r ℂ) (X : CMatrix (a × r)) :
    (Φ.prod (Channel.idChannel r')).map
        (((1 : CMatrix a) ⊗ₖ W) * X * ((1 : CMatrix a) ⊗ₖ W)ᴴ) =
      ((1 : CMatrix b) ⊗ₖ W) * (Φ.prod (Channel.idChannel r)).map X *
        ((1 : CMatrix b) ⊗ₖ W)ᴴ := by
  rw [prod_id_map_ofKraus r' Φ.map_eq_ofKraus, prod_id_map_ofKraus r Φ.map_eq_ofKraus,
    ofKraus_apply, ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- `K k ⊗ 1` commutes past `1 ⊗ W`: both products are `K k ⊗ W`
  have hcomm : Φ.kraus k ⊗ₖ (1 : CMatrix r') * ((1 : CMatrix a) ⊗ₖ W) =
      (1 : CMatrix b) ⊗ₖ W * (Φ.kraus k ⊗ₖ (1 : CMatrix r)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  calc Φ.kraus k ⊗ₖ (1 : CMatrix r') * ((1 : CMatrix a) ⊗ₖ W * X * ((1 : CMatrix a) ⊗ₖ W)ᴴ) *
        (Φ.kraus k ⊗ₖ (1 : CMatrix r'))ᴴ
      = Φ.kraus k ⊗ₖ (1 : CMatrix r') * ((1 : CMatrix a) ⊗ₖ W) * X *
          (Φ.kraus k ⊗ₖ (1 : CMatrix r') * ((1 : CMatrix a) ⊗ₖ W))ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (1 : CMatrix b) ⊗ₖ W * (Φ.kraus k ⊗ₖ (1 : CMatrix r)) * X *
          ((1 : CMatrix b) ⊗ₖ W * (Φ.kraus k ⊗ₖ (1 : CMatrix r)))ᴴ := by
        rw [hcomm]
    _ = (1 : CMatrix b) ⊗ₖ W * (Φ.kraus k ⊗ₖ (1 : CMatrix r) * X *
          (Φ.kraus k ⊗ₖ (1 : CMatrix r))ᴴ) * ((1 : CMatrix b) ⊗ₖ W)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- A channel out of a nonempty system has a nonempty output system (trace preservation). -/
theorem nonempty_of_channel [Nonempty a] (Φ : Channel a b) : Nonempty b := by
  by_contra hb
  rw [not_nonempty_iff] at hb
  have h := Φ.tracePreserving 1
  have h0 : (Φ.map 1).trace = 0 := by
    haveI := hb
    simp [Matrix.trace]
  rw [h0, Matrix.trace_one] at h
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h.symm

/-- The diamond distance depends only on the maps. -/
theorem diamond_congr [Nonempty a] {Φ Φ' Ψ Ψ' : Channel a b} (h : Φ.map = Φ'.map)
    (h' : Ψ.map = Ψ'.map) : Φ.diamondTraceDistance Ψ = Φ'.diamondTraceDistance Ψ' := by
  rw [channel_ext h, channel_ext h']

end ChannelMaps

/-! ### Kraus channels, isometry channels and dilation channels (in `Type`) -/

section KrausChannels

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

@[simp] theorem krausChannel_map {κ : Type} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) : (krausChannel K hK).map = MatrixMap.ofKraus K :=
  rfl

theorem krausChannel_congr {κ : Type} [Fintype κ] [DecidableEq κ] {K K' : κ → Matrix b a ℂ}
    (h : K = K') (hK : ∑ k, (K k)ᴴ * K k = 1) (hK' : ∑ k, (K' k)ᴴ * K' k = 1) :
    krausChannel K hK = krausChannel K' hK' := by
  subst h
  rfl

/-- Every channel with a Kraus family is the Kraus channel of that family. -/
theorem eq_krausChannel {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Channel a b}
    {K : κ → Matrix b a ℂ} (hΦ : Φ.map = MatrixMap.ofKraus K) :
    Φ = krausChannel K (kraus_complete_of_map hΦ) :=
  channel_ext hΦ

/-- Reindexing the Kraus index of a Kraus channel. -/
theorem krausChannel_equiv {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ≃ ι) (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    krausChannel (fun k => K (e k)) (complete_comp_equiv e hK) = krausChannel K hK :=
  channel_ext (ofKraus_equiv e K)

/-- Composition of Kraus channels (index of the channel applied first first). -/
theorem krausChannel_comp_krausChannel {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (L : ι → Matrix c b ℂ) (hL : ∑ i, (L i)ᴴ * L i = 1) (K : κ → Matrix b a ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) :
    (krausChannel L hL).comp (krausChannel K hK) =
      krausChannel (fun p : κ × ι => L p.2 * K p.1) (kraus_comp_complete hK hL) :=
  channel_ext (comp_map_ofKraus (krausChannel_map K hK) (krausChannel_map L hL))

/-- Composition of Kraus channels in the UB plan's order: the outer index first. -/
theorem comp_krausChannel_map {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (K : ι → Matrix c b ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (K' : κ → Matrix b a ℂ) (hK' : ∑ k, (K' k)ᴴ * K' k = 1) :
    ((krausChannel K hK).comp (krausChannel K' hK')).map =
      MatrixMap.ofKraus (fun p : ι × κ => K p.1 * K' p.2) := by
  rw [comp_map_ofKraus (krausChannel_map K' hK') (krausChannel_map K hK)]
  exact ofKraus_equiv (Equiv.prodComm κ ι) (fun p : ι × κ => K p.1 * K' p.2)

/-- `(Φ ⊗ id_r)` for a Kraus channel `Φ`. -/
theorem krausChannel_prod_id {κ : Type} [Fintype κ] [DecidableEq κ] (r : Type) [Fintype r]
    [DecidableEq r] (K : κ → Matrix b a ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    (krausChannel K hK).prod (Channel.idChannel r) =
      krausChannel (fun k => K k ⊗ₖ (1 : CMatrix r))
        (ICO.EmbeddingChannels.tensor_complete (M := r) K hK) :=
  channel_ext (prod_id_map_ofKraus r (krausChannel_map K hK))

/-- The oracle `A ⊗ id_M` of the trees (`ICO.AllChannelDilation.oracleChannel`) is the Kraus
channel of `A i ⊗ 1`. -/
theorem oracleChannel_map {M I : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    (U : I → CMatrix a) (hU : ∑ i, (U i)ᴴ * U i = 1) :
    (ICO.AllChannelDilation.oracleChannel (M := M) U hU).map =
      MatrixMap.ofKraus (fun i => U i ⊗ₖ (1 : CMatrix M)) :=
  rfl

/-! #### Isometry channels -/

/-- The channel `X ↦ V X Vᴴ` of an isometry `V` (UB plan: `isoChannel`). -/
def isoChannel (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : Channel a b :=
  krausChannel (fun _ : Unit => V) (by rw [Fintype.sum_unique]; exact hV)

theorem isoChannel_map (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) :
    (isoChannel V hV).map = MatrixMap.ofKraus (fun _ : Unit => V) :=
  rfl

@[simp] theorem isoChannel_apply (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) (X : CMatrix a) :
    (isoChannel V hV).map X = V * X * Vᴴ := by
  rw [isoChannel_map, ofKraus_apply, Fintype.sum_unique]

theorem isoChannel_congr {V V' : Matrix b a ℂ} (h : V = V') (hV : Vᴴ * V = 1)
    (hV' : V'ᴴ * V' = 1) : isoChannel V hV = isoChannel V' hV' := by
  subst h
  rfl

/-- The identity isometry gives the identity channel. -/
theorem isoChannel_one (h : (1 : CMatrix a)ᴴ * 1 = 1) :
    isoChannel (1 : CMatrix a) h = Channel.idChannel a :=
  channel_ext rfl

/-- `isoChannel` agrees with ICO's `ClassicalDilation.isometryChannel`. -/
theorem isoChannel_eq_isometryChannel (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) :
    isoChannel V hV = ICO.ClassicalDilation.isometryChannel V hV :=
  channel_ext rfl

/-- Precomposition with an isometry: family `K k * V`. -/
theorem comp_isoChannel_map {κ : Type*} [Fintype κ] {Φ : Channel b c} {K : κ → Matrix c b ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) :
    (Φ.comp (isoChannel V hV)).map = MatrixMap.ofKraus (fun k => K k * V) := by
  rw [comp_map_ofKraus (isoChannel_map V hV) hΦ]
  exact (ofKraus_equiv (Equiv.punitProd κ).symm (fun p : Unit × κ => K p.2 * V)).symm

/-- Postcomposition with an isometry: family `W * K k`. -/
theorem isoChannel_comp_map {κ : Type*} [Fintype κ] {Φ : Channel a b} {K : κ → Matrix b a ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (W : Matrix c b ℂ) (hW : Wᴴ * W = 1) :
    ((isoChannel W hW).comp Φ).map = MatrixMap.ofKraus (fun k => W * K k) := by
  rw [comp_map_ofKraus hΦ (isoChannel_map W hW)]
  exact (ofKraus_equiv (Equiv.prodPUnit κ).symm (fun p : κ × Unit => W * K p.1)).symm

theorem krausChannel_comp_isoChannel {κ : Type} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix c b ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) :
    (krausChannel K hK).comp (isoChannel V hV) =
      krausChannel (fun k => K k * V) (kraus_mul_iso_complete hK hV) :=
  channel_ext (comp_isoChannel_map (krausChannel_map K hK) V hV)

theorem isoChannel_comp_krausChannel {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : Matrix c b ℂ) (hW : Wᴴ * W = 1) (K : κ → Matrix b a ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    (isoChannel W hW).comp (krausChannel K hK) =
      krausChannel (fun k => W * K k) (iso_mul_kraus_complete hW hK) :=
  channel_ext (isoChannel_comp_map (krausChannel_map K hK) W hW)

theorem isoChannel_comp_isoChannel (W : Matrix c b ℂ) (hW : Wᴴ * W = 1) (V : Matrix b a ℂ)
    (hV : Vᴴ * V = 1) :
    (isoChannel W hW).comp (isoChannel V hV) = isoChannel (W * V) (iso_mul hW hV) :=
  channel_ext (isoChannel_comp_map (isoChannel_map V hV) W hW)

theorem isoChannel_prod_id (r : Type) [Fintype r] [DecidableEq r] (V : Matrix b a ℂ)
    (hV : Vᴴ * V = 1) :
    (isoChannel V hV).prod (Channel.idChannel r) =
      isoChannel (V ⊗ₖ (1 : CMatrix r)) (iso_kron_one hV) :=
  channel_ext (prod_id_map_ofKraus r (isoChannel_map V hV))

/-! #### Dilation channels: an isometry followed by a partial trace -/

/-- "Apply the isometry `V : a → b ⊗ Z`, then discard `Z`" (UB plan: `dilChannel`); its Kraus
family is `krausOf V`.  The output map of a protocol (`TC.Protocol.post`) and the boxes given by
isometries (`LC.Family`, `TC.EnvBox.iso`) are of this form. -/
def dilChannel {Z : Type} [Fintype Z] [DecidableEq Z] (V : Matrix (b × Z) a ℂ)
    (hV : Vᴴ * V = 1) : Channel a b :=
  krausChannel (krausOf V) (krausOf_complete hV)

theorem dilChannel_map {Z : Type} [Fintype Z] [DecidableEq Z] (V : Matrix (b × Z) a ℂ)
    (hV : Vᴴ * V = 1) : (dilChannel V hV).map = MatrixMap.ofKraus (krausOf V) :=
  rfl

theorem dilChannel_apply {Z : Type} [Fintype Z] [DecidableEq Z] (V : Matrix (b × Z) a ℂ)
    (hV : Vᴴ * V = 1) (X : CMatrix a) :
    (dilChannel V hV).map X = QIT.partialTraceB (V * X * Vᴴ) :=
  ofKraus_krausOf_apply V X

/-- Every Kraus channel is the dilation channel of its Stinespring matrix. -/
theorem krausChannel_eq_dilChannel {κ : Type} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) : krausChannel K hK = dilChannel (stine K) (stine_isometry hK) :=
  channel_ext rfl

end KrausChannels

end
end Indefinite.TC
