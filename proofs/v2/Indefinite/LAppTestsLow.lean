import Indefinite.LAppTestsLowA

/-!
# Low-range Bell-bra tests `Γ_{st}`, path-0 vectors `ψ_π` and fresh halves (`LAppTestsLow`)

Tier C module `LAppTestsLow` (row `LAppTestsLow` of Tier C outline Part 5.7, Lemma 9
chain).  The first, self-contained part `LAppTestsLowA` (addresses `Ireg`, `Oreg`, tag lenses,
box-level freshness identities for `LC.box1`, configuration spaces `PsiCfg`/`MidCfg`/`RestCfg`,
register layouts `psiRegs`/`outRegs`/`refEnvRegs`, tag projectors `tagPProj`/`tagCProj`) is
imported and re-exported; consumers (`LAppExtract`, `LAppOrderedMass`, ...) import this file only.

**Paper.**
* Appendix B (`sections/force.tex`, `sec:both`): "Write `ψ_second, ψ_first` for the corrected
  vectors restricted to path 0 and the correct control, dropping that control.  The cross block
  `f = Tr_rest |ψ_second⟩⟨ψ_first|` is on `F, R`."
* Appendix C (`sections/locations.tex`, `app:locations`): "At each tagged call write `P` for the
  outward path `0 → 1` and `C` for the successful return `1 → 0`.  In the environment let `I_i`
  hold the input and `O_i` the fresh half. ... In particular, `Γ_{st}` selects a successful return
  of `A` at `s` and an outward call of `B` at `t`.  It applies the three normalized Bell bras on
  `(F, O_s)`, `(I_s, O_t)`, `(R, I_t)` and drops the two tags.  We allow either time order of
  `s, t`.  Exchanging their roles gives `Γ_{ts}`, with `B` returning and `A` going out.  Both maps
  leave the same registers, so we can take inner products of the resulting vectors."  Eq.
  `(eq:shortest)` pairs `Γ_{ts} (D_X)_R (D_Z)_{O_s} ψ_first` with `Γ_{st} (D_Y)_R ψ_second`;
  eq. `(eq:orderedmass)` bounds `𝔼 ∑_{s<t} ‖Γ_{st} D_R E_{O_t} ψ_π‖²`.  In `[L11]` (`locations.tex`
  275–279): "fix the return position, move any middle filter across its Bell bra to the common
  center by transposition, and apply `(eq:portbound)` to the joint outward list."
* Appendix D (`sections/weights.tex`): `‖Γ_{st} D_R E_{O_t} ψ_π‖²` is the unweighted form of
  `⟨Q_s B_t E_{st}⟩_{ψ_π}`, and averaging over an untouched fresh half `O_t` centers tests at
  slot `t`.

**Plan.**  Tier C outline Part 5.7 (row `LAppTestsLow`: imports `LCFamily1`, `LCPurified`,
`TCRegisterOps`; consumers `LAppExtract`, `LAppOrderedMass`), Part 3.2 (split rule), R5 (two-list
from the start), R6 (registers on `TCRegisters`); lower-bound appendix outline Def B.3, `[L5]`,
`[L7]`, `[L11]`, `[L12]`, `[L20]` and §5.3 entry `LAppTestsLow` (`Ireg`, `Oreg`, `Γ`, `ψ`,
`restrictPath0Control`, `Γ_eq_bellBras`, `move_E_across_bell`, `fresh_halves_mixed`).

## Contents

* **Corrected outputs and path-0 restriction:**
  * `corrLow`, `ctrlPath0ProjLow`, `wLow` (definitionally equal to `LC.corr1`, `LC.ctrlPath0Proj`,
    `LC.corr1W` in `LCScore`, without importing `LCScore`);
  * `restrictPath0Control` (restricts an output vector to path `0` and control `orderCtrl π`,
    dropping that control, landing in `PsiCfg`);
  * `ψ` (plan name: `restrictPath0Control` applied to `wLow`), `psiCross` (definitionally equal to
    `LC.circuitCross`), `psiScore` (the index sum `∑ X̄_{aj} Y_{gi} f_{(a,i),(g,j)}`, matching
    `LC.circuitScore_eq_sum`);
  * `ψ_apply`, `ψ_one` (fixed error: no terminal rotations), `restrictPath0Control_op1`,
    `restrictPath0Control_op2`, `normSq_ψ_eq_ctrlPath0Proj`, `continuous_ψ`.
* **The Bell-bra test `Γ` (Def B.3) and its two-stage factorization:**
  * `braFO s : PsiCfg → MidCfg` (applies `⟨Φ|_{F, O_s}` on `C`-tagged slot `s` and drops tag `s`,
    retaining `I_s`);
  * `braPair t : MidCfg → RestCfg` (applies `⟨Φ|_{I_s, O_t}` and `⟨Φ|_{R, I_t}` on `P`-tagged slot
    `t` and drops tag `t`);
  * `midCenterOp M_R M_I` (acts by `M_R` on `R` and `M_I` on `I_s` in `MidCfg`);
  * `Γ s t : PsiCfg → RestCfg` (Def B.3: `s` returning `C`-tagged, `t` outward `P`-tagged; `0`
    when `s = t`);
  * `Γ_self`, `braFO_mulVec_apply`, `braPair_mulVec_apply`, `Γ_eq_bellBras` (explicit `mulVec`
    sum over the three Bell bras), `braPair_mul_braFO` (`braPair t * braFO s = Γ s t` for all
    `s, t`), `braFO_conjTranspose_mul_braFO`, `Γ_conjTranspose_mul_Γ`, `normSq_Γ_mulVec`;
  * `move_E_across_bell` (`Γ s t * op1 (Oreg t) E = Γ s t * op1 (Ireg s) Eᵀ`), plus the companions
    `move_F_across_bell`, `move_R_across_bell` and `braFO_mul_op1_ref_slotIn`;
  * `inner_Γ_swap` (explicit index expansion of `⟨Γ t s *ᵥ x, Γ s t *ᵥ y⟩` for `eq:shortest`).
* **Untouched fresh halves (`fresh_halves_mixed`):**
  * `freshReducedState P s isRet v` (unnormalized reduced density matrix of `O_s` on the `P`- or
    `C`-tagged slice at slot `s`) and `trace_mul_freshReducedState`;
  * `slotOp_conjTranspose_mul_avAt`: `S_sᴴ (1 ⊗ M) S_s = S_sᴴ (1 ⊗ av_{O_s} M) S_s` for every
    test `M` on the tagged block of slot `s` (and `slotOp_conjTranspose_mul_centered`: if
    `av_{O_s} M = 0`, `M` is centered at slot `s`);
  * `fresh_expect_eq_avAt`: in `LC.final` for isometric boxes, any test `M` supported up to slot
    `s` on the tagged block of `s` has the same expectation as `av_{O_s} M`;
  * `fresh_halves_mixed`: the reduced state of an untouched fresh half `O_s` in `LC.final` is
    maximally mixed, `freshReducedState P s isRet v = ((2^k)⁻¹ * Tr) • 1`.

## How consumers use this file

* `LAppExtract` and `LAppSequences`: `ψ`, `psiCross`, `psiScore`, `Γ`, `Γ_eq_bellBras`,
  `inner_Γ_swap`, `slotsA`, `slotsB`, `slotLab`.
* `LAppOrderedMass`: `wLow = LC.corr1W`, `psiCross = LC.circuitCross` (both `rfl`),
  `normSq_ψ_eq_ctrlPath0Proj`, `Γ`, `braFO`, `braPair`, `braPair_mul_braFO`,
  `braFO_conjTranspose_mul_braFO`, `move_E_across_bell`, `braFO_mul_op1_ref_slotIn`,
  `tagPOutLens`/`tagCOutLens`/`tagPJointLens` and `box1_tagPOut_effect`, `box1_tagCOut_effect`,
  `box1_tagPJoint_effect` (for `LAppExceptional`).
* `LAppWeightsDef`, `LAppRetained`, `LAppMeanLow`, `LAppNormLow`, `LAppDerivLow`,
  `LAppFixedWeights`: `Ireg`, `Oreg`, `psiRegs`, `outRegs`, `refEnvRegs`, `tagPProj`, `tagCProj`,
  `Γ_conjTranspose_mul_Γ`, `normSq_Γ_mulVec`, `slotOp_conjTranspose_mul_avAt`,
  `slotOp_conjTranspose_mul_centered`, `fresh_expect_eq_avAt`, `fresh_halves_mixed`.

## Proof routes

* `ψ_apply`: unfold `ψ`, `restrictPath0Control`, `wLow`, `LC.outRefOp`, `corrLow`; the only row of
  `corrLow` hitting `((orderCtrl π, S.lvl .zero h d), ref)` is `((orderCtrl π, S.lvl .zero h d'),
  ref)` with entry `((if π then θ.UA else θ.VB).get h) d' d` (`S.coreOp_apply_lvl_lvl`,
  `S.pathProj`, `Matrix.conjTranspose_apply`).
* `restrictPath0Control_op1`, `restrictPath0Control_op2`: entrywise (`Matrix.mulVec`, `dotProduct`),
  splitting on the address `a`; for `.out`, `S.data (S.lvl .zero h d) = some d` and
  `S.setData (S.lvl .zero h d) d' = S.lvl .zero h d'`; for other addresses the system coordinate is
  untouched (`TC.Regs.cfg_op1_of_ne_out`, `TC.Regs.cfg_op2_of_ne_out`).
* `normSq_ψ_eq_ctrlPath0Proj`: expand the right-hand sum over `((C, x), z), ref, env` using
  `S.sum_eq`, `TC.Path.sum_univ`, `Fin.sum_univ_two`; `ctrlPath0ProjLow S (orderCtrl π)` selects
  exactly `C = orderCtrl π` and `x = S.lvl .zero h d`.
* `braFO_mulVec_apply`, `braPair_mulVec_apply`, `Γ_eq_bellBras`: expand `Matrix.mulVec` and
  `dotProduct`; the `if` conditions fix all coordinates outside the summed data indices
  (`Finset.sum_ite_eq`, `Function.update_idem`, `Function.update_eq_self`,
  `isSlotTagC_eq_true_iff`, `isSlotTagP_eq_true_iff`).
* `braPair_mul_braFO`: entrywise; for `s = t` no intermediate `ω'` satisfies both `ω'.2.2 s = none`
  and `ω'.2.2 s = some _`; for `s ≠ t` there is a unique intermediate `ω'` (`env' = update ω.2.2 s
  none`, `u = I_s(ω)`) and `((√n)⁻¹)^2 * (√n)⁻¹ = ((√n)⁻¹)^3`.
* `braFO_conjTranspose_mul_braFO`, `Γ_conjTranspose_mul_Γ`: entrywise from the definitions and
  `TC.Regs.bellAt`, `LC.bellProj_apply`; for `Γ_conjTranspose_mul_Γ`, the three pairs `(F, O_s)`,
  `(I_s, O_t)`, `(R, I_t)` are disjoint for `s ≠ t`, and `star (((√n)⁻¹)^3) * ((√n)⁻¹)^3 = (n⁻¹)^3`
  by `Real.mul_self_sqrt` (`0 ≤ (2 : ℝ) ^ k`).
* `move_E_across_bell`, `move_F_across_bell`, `move_R_across_bell`, `braFO_mul_op1_ref_slotIn`:
  entrywise (`TC.Lens.mul_op_apply_of_get`, `TC.Lens.mul_op_apply_of_get_eq_none`); for `s = t`
  both sides are `0` (`Γ_self`); for `s ≠ t` only the single updated configuration survives in the
  sum (`Finset.sum_eq_single`).
* `inner_Γ_swap`: unfold `dotProduct`, `Fintype.sum_prod_type`, substitute `Γ_eq_bellBras` on both
  factors and factor `star (((√n)⁻¹)^3) * ((√n)⁻¹)^3 = (n⁻¹)^3`.
* `slotOp_conjTranspose_mul_avAt`: entrywise on `((x₁, m₁), r₁, e₁)` and `((x₂, m₂), r₂, e₂)`
  using `LC.slotOp_apply`; only `m₁ = m₂`, `e₁ s = none`, `e₂ s = none` survive, leaving
  `∑ l₁ l₂, M (r₁, e₁[s ↦ l₁]) (r₂, e₂[s ↦ l₂]) * ((K_s l₁)ᴴ * K_s l₂) x₁ x₂`; `hM` restricts
  `l₁, l₂` to `tagP`/`tagC`, `box1_kraus_tagP_adj_mul_tagC` drops mixed blocks, and on `tagP`-`tagP`
  and `tagC`-`tagC` the product `(K l₁)ᴴ * K l₂` carries `δ_{v₁, v₂}` independent of `v₁`, so
  summing over `v₁, v₂` agrees with inserting `avAt (Oreg s)` (`TC.Regs.avAt_apply_of_get`).
* `fresh_expect_eq_avAt`: cancel `postOp`, `midOp j` (`j ≥ s`) and `slotOp j` (`j > s`) using
  `LC.postOp_isometry`, `LC.midOp_isometry`, `LC.slotOp_adj_mul`, `LC.blankProj_mulVec_history`
  (using `hSupp`, which is preserved by `avAt (Oreg s)`), then apply `slotOp_conjTranspose_mul_avAt`
  at `history φ s`.
* `fresh_halves_mixed`: entrywise via `trace_mul_freshReducedState` at `E = Matrix.single b a 1`
  and `fresh_expect_eq_avAt` with `M = tagProjEnv * op1 (Oreg s) (Matrix.single b a 1)` (whose
  `avAt (Oreg s)` is `(if a = b then (2^k : ℂ)⁻¹ else 0) • tagProjEnv`, by `TC.Regs.avAt_op1` and
  commutation with `tagProjEnv`).

Private helpers go in the namespace `Indefinite.LApp.LAppTestsLowAux`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Corrected outputs `wLow`, path-0 vector `ψ`, cross block and score -/

section Psi

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The path-0 terminal rotation `∑_h |0, h⟩⟨0, h| ⊗ T_h + (1 - Π_0)` on `Fin D` (mirror of
`LC.path0Rot`). -/
def path0RotLow (S : TC.Sectors k D) (T : LC.Pair (TC.Dat k)) : CMatrix (Fin D) :=
  (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
    (T.get h : CMatrix (TC.Dat k))) + (1 - S.pathProj .zero)

/-- The terminal unitary pair of the returning box in order `π` (`V` for `false` = *first*, `U`
for `true` = *second*; mirror of `LC.retPair`). -/
def retPairLow (π : Bool) (θ : LC.Theta1 k κ) : LC.Pair (TC.Dat k) :=
  if π then θ.UA else θ.VB

/-- The regime-1 terminal correction `C_π` on output ⊗ reference (definitionally equal to
`LC.corr1`). -/
def corrLow (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k κ) :
    CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      path0RotLow S (retPairLow π θ) +
    (1 - Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) ⊗ₖ
      (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (LC.Ref k))

/-- The projector `Π^C_c Π_0` onto control `c` and target path `0` on output ⊗ reference
(definitionally equal to `LC.ctrlPath0Proj`). -/
def ctrlPath0ProjLow (S : TC.Sectors k D) (c : Fin 2) : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((Matrix.single c c 1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- The corrected purified output `w_π = (C_π ⊗ 1)ᴴ v_π` of `P` on the regime-1 family
(definitionally equal to `LC.corr1W`). -/
def wLow (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : LC.Theta1 k κ) :
    LowOmegaOut P k κ → ℂ :=
  (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (corrLow S π θ))ᴴ *ᵥ
    LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)

/-- Restrict an output vector to target path `0` and control `orderCtrl π`, dropping that control
(`force.tex` `sec:both`, Def B.3). -/
def restrictPath0Control (S : TC.Sectors k D) (π : Bool) (v : LowOmegaOut P k κ → ℂ) :
    PsiCfg P k κ → ℂ :=
  fun (((d, h), z), ref, env) =>
    v (((LC.orderCtrl π, S.lvl .zero h d), z), ref, env)

/-- **The path-0, dropped-control vector `ψ_π`** (Def B.3, plan `ψ`): the corrected output
`w_π` restricted to target path `0` and the correct control `orderCtrl π`, with that control
dropped. -/
def ψ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : LC.Theta1 k κ) :
    PsiCfg P k κ → ℂ :=
  restrictPath0Control P S π (wLow P S pA ηA pB ηB r π θ)

/-- The cross block `f = Tr_rest |ψ_second⟩⟨ψ_first|` on `(F, R) = Dat k × Dat k` (definitionally
equal to `LC.circuitCross`). -/
def psiCross (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) :
    CMatrix (TC.Dat k × TC.Dat k) :=
  Matrix.of fun p q =>
    ∑ z : P.Junk, ∑ c : Fin 2, ∑ h : Fin 2, ∑ h' : Fin 2, ∑ env : LowEnv P k κ,
      ψ P S pA ηA pB ηB r true θ (((p.1, h), z), (c, p.2, h'), env) *
        star (ψ P S pA ηA pB ηB r false θ (((q.1, h), z), (c, q.2, h'), env))

/-- The circuit score `∑_{a,i,g,j} conj(X_{aj}) Y_{gi} f_{(a,i),(g,j)}` (equal to
`LC.circuitScore` by `LC.circuitScore_eq_sum`). -/
def psiScore (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ) : ℂ :=
  ∑ a : TC.Dat k, ∑ i : TC.Dat k, ∑ g : TC.Dat k, ∑ j : TC.Dat k,
    star (θ.X a j) * θ.Y g i * psiCross P S pA ηA pB ηB r θ (a, i) (g, j)

/-! ### Private helpers -/

private theorem update_none_eq_self {L : ℕ} {α : Type*} [DecidableEq α] {s : Fin L}
    {env : Fin L → Option α} (hs : env s = none) : Function.update env s none = env := by
  funext j
  by_cases hj : j = s
  · subst hj; simp [hs]
  · simp [Function.update_of_ne hj]

private theorem lens_op_mulVec_of_get {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {ω : Ω} {u : V}
    (hω : ℓ.get ω = some u) (M : Matrix V V ℂ) (w : Ω → ℂ) :
    (ℓ.op M *ᵥ w) ω = ∑ u' : V, M u u' * w (ℓ.set ω u') := by
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using
    TC.Lens.op_mul_apply_of_get hℓ hω M (Matrix.of fun a _ => w a) ω

private theorem lens_op_mulVec_of_get_none {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] (ℓ : TC.Lens Ω V) {ω : Ω} (hω : ℓ.get ω = none)
    (M : Matrix V V ℂ) (w : Ω → ℂ) :
    (ℓ.op M *ᵥ w) ω = 0 := by
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    TC.Lens.op_mul_apply_of_get_eq_none hω M (Matrix.of fun a _ => w a) ω

private theorem rect_mul_op_apply_of_get {β α V : Type*} [Fintype α] [DecidableEq α]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens α V} (hℓ : ℓ.Lawful) {ω : α} {u : V}
    (hω : ℓ.get ω = some u) (A : Matrix V V ℂ) (B : Matrix β α ℂ) (ω' : β) :
    (B * ℓ.op A) ω' ω = ∑ u' : V, B ω' (ℓ.set ω u') * A u' u :=
  TC.Lens.mul_op_apply_of_get hℓ hω A (Matrix.of fun _ x => B ω' x) ω

private theorem rect_mul_op_apply_of_get_eq_none {β α V : Type*} [Fintype α] [DecidableEq α]
    [Fintype V] [DecidableEq V] {ℓ : TC.Lens α V} {ω : α} (hω : ℓ.get ω = none)
    (A : Matrix V V ℂ) (B : Matrix β α ℂ) (ω' : β) :
    (B * ℓ.op A) ω' ω = 0 :=
  TC.Lens.mul_op_apply_of_get_eq_none hω A (Matrix.of fun _ x => B ω' x) ω

private theorem inner_mulVec_conj {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix β α ℂ) (M : CMatrix β) (v : α → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (M *ᵥ (U *ᵥ v)) = star v ⬝ᵥ ((Uᴴ * M * U) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

private theorem sum_eq_sum_of_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e) (g : β → ℂ)
    (hg : ∀ b : β, (∀ a : α, b ≠ e a) → g b = 0) :
    ∑ b : β, g b = ∑ a : α, g (e a) := by
  classical
  have hsub : ∑ b ∈ Finset.univ.image e, g b = ∑ b : β, g b :=
    Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
      hg b fun a ha => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)
  rw [← hsub, Finset.sum_image fun _ _ _ _ h => he h]

private theorem star_inv_sqrt_mul_low {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs]

private theorem single_mul_single_fin2_low (i j j' l : Fin 2) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

private theorem coreOp_sum_mid_low (S : TC.Sectors k D) (P : Matrix TC.Path TC.Path ℂ)
    (A : CMatrix (TC.Dat k)) {β : Type*} (s : Finset β) (f : β → CMatrix (Fin 2)) :
    S.coreOp P (∑ a ∈ s, f a) A = ∑ a ∈ s, S.coreOp P (f a) A :=
  map_sum (AddMonoidHom.mk' (fun Q => S.coreOp P Q A) (fun Q Q' => S.coreOp_add_mid P Q Q' A)) f s

private theorem one_kron_mulVec_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (B : CMatrix β) (v : α × β → ℂ) (x : α) (q : β) :
    (((1 : CMatrix α) ⊗ₖ B) *ᵥ v) (x, q) = ∑ q' : β, B q q' * v (x, q') := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [hx'.symm]
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem continuous_finsetSum_low {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_history_low (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (φ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (t : ℕ) :
    Continuous fun θ : LC.Theta1 k κ =>
      LC.history P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso φ t := by
  induction t with
  | zero =>
    simpa only [LC.history_zero] using continuous_const
  | succ t ih =>
    refine continuous_pi fun ⟨⟨x, m⟩, ref, env⟩ => ?_
    by_cases ht : t < P.L
    · simp only [LC.history_succ P _ _ φ ht, LC.midOp_mulVec_apply]
      refine continuous_finsetSum_low _ fun ⟨y₁, y₂⟩ _ => continuous_const.mul ?_
      simp only [LC.slotOp_mulVec_apply]
      cases env ⟨t, ht⟩ with
      | none => exact continuous_const
      | some l =>
        refine continuous_finsetSum_low _ fun x' _ => ?_
        have hk : Continuous fun θ : LC.Theta1 k κ =>
            P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
              (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) ⟨t, ht⟩ l y₁ x' := by
          unfold TC.Protocol.slotKraus TC.Protocol.boxKraus
          cases P.pattern ⟨t, ht⟩
          · cases l with
            | inl la =>
              simp only [Sum.elim_inl, TC.krausOf_apply]
              exact (LC.continuous_boxA1_iso S pA ηA).matrix_elem (y₁, la) x'
            | inr lb => exact continuous_const
          · cases l with
            | inl la => exact continuous_const
            | inr lb =>
              simp only [Sum.elim_inr, TC.krausOf_apply]
              exact (LC.continuous_boxB1_iso S pB ηB r).matrix_elem (y₁, lb) x'
        exact hk.mul ((continuous_apply ((x', y₂), ref, Function.update env ⟨t, ht⟩ none)).comp ih)
    · simpa only [LC.history_succ_of_le P _ _ φ (not_lt.mp ht)] using
        (continuous_apply ((x, m), ref, env)).comp ih

/-- Explicit entry formula for `ψ_π`: on path `0` and control `orderCtrl π`, `(C_π)ᴴ` applies
`((retPairLow π θ).get h)ᴴ` to the final data register `F`. -/
theorem ψ_apply (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (θ : LC.Theta1 k κ)
    (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (ref : LC.Ref k) (env : LowEnv P k κ) :
    ψ P S pA ηA pB ηB r π θ (((d, h), z), ref, env) =
      ∑ d' : TC.Dat k,
        star (((retPairLow π θ).get h : CMatrix (TC.Dat k)) d' d) *
          LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
            (((LC.orderCtrl π, S.lvl .zero h d'), z), ref, env) := by
  unfold ψ restrictPath0Control wLow
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, LC.outRefOp_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k)]
  rw [Finset.sum_eq_single (LC.orderCtrl π)]
  · rw [S.sum_eq]
    have hunused : ∑ j : Fin (D - 6 * 2 ^ k), ∑ z' : P.Junk, ∑ ref' : LC.Ref k,
        ∑ env' : LowEnv P k κ,
          star (if z' = z ∧ env' = env then
            corrLow S π θ ((LC.orderCtrl π, S.unusedLvl j), ref')
              ((LC.orderCtrl π, S.lvl .zero h d), ref) else 0) *
          LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
            (((LC.orderCtrl π, S.unusedLvl j), z'), ref', env') = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z' _ =>
        Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
      simp [corrLow, path0RotLow, Matrix.kroneckerMap_apply, Matrix.one_apply,
        TC.Sectors.pathProj, TC.Sectors.coreOp_apply_unusedLvl_left]
    rw [hunused, add_zero, TC.Path.sum_univ]
    have hne_path : ∀ (px : TC.Path), px ≠ .zero →
        ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ z' : P.Junk, ∑ ref' : LC.Ref k,
          ∑ env' : LowEnv P k κ,
            star (if z' = z ∧ env' = env then
              corrLow S π θ ((LC.orderCtrl π, S.lvl px h' d'), ref')
                ((LC.orderCtrl π, S.lvl .zero h d), ref) else 0) *
            LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
              (((LC.orderCtrl π, S.lvl px h' d'), z'), ref', env') = 0 := by
      intro px hpx
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
        Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
        Finset.sum_eq_zero fun env' _ => ?_
      simp [corrLow, path0RotLow, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.single_apply, TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl, hpx, Ne.symm hpx]
    rw [hne_path .one (by decide), hne_path .bot (by decide), add_zero, add_zero]
    rw [Finset.sum_eq_single h]
    · refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single ref]
        · rw [Finset.sum_eq_single env]
          · fin_cases h <;> simp [corrLow, path0RotLow, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.single_apply, TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl]
          · intro env' _ henv'; simp [henv']
          · intro h0; exact absurd (Finset.mem_univ env) h0
        · intro ref' _ href'
          refine Finset.sum_eq_zero fun env' _ => ?_
          simp [corrLow, Matrix.kroneckerMap_apply, Matrix.one_apply, href']
        · intro h0; exact absurd (Finset.mem_univ ref) h0
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
        simp [hz']
      · intro h0; exact absurd (Finset.mem_univ z) h0
    · intro h' _ hh'
      refine Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun z' _ =>
        Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
      fin_cases h <;> fin_cases h' <;>
        simp [corrLow, path0RotLow, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.single_apply, TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl] at hh' ⊢
    · intro h0; exact absurd (Finset.mem_univ h) h0
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun z' _ =>
      Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
    simp [corrLow, Matrix.kroneckerMap_apply, Matrix.one_apply, hc', Ne.symm hc']
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- With no terminal rotations (`U = V = 1`, fixed error), `ψ_π` is the uncorrected purified output
restricted to path `0` and control `orderCtrl π`. -/
theorem ψ_one (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (t : TC.HiddenTriple (TC.Dat k) κ) :
    ψ P S pA ηA pB ηB r π (t, (1, 1)) =
      restrictPath0Control P S π
        (LC.final P (LC.boxA1 S pA ηA (t, (1, 1))).iso (LC.boxB1 S pB ηB r (t, (1, 1))).iso
          (LC.basisInput S π)) := by
  funext ⟨⟨⟨d, h⟩, z⟩, ref, env⟩
  rw [ψ_apply]
  have hget : ((retPairLow π (t, (1, 1))).get h : CMatrix (TC.Dat k)) = 1 := by
    cases π <;> fin_cases h <;> rfl
  simp only [hget, Matrix.one_apply, restrictPath0Control]
  rw [Finset.sum_eq_single d]
  · simp
  · intro d' _ hd'
    simp [hd']
  · intro hd
    exact absurd (Finset.mem_univ d) hd

/-- `restrictPath0Control` intertwines `outRegs.op1` with `psiRegs.op1` at every address. -/
theorem restrictPath0Control_op1 (S : TC.Sectors k D) (π : Bool) (a : TC.Addr P.L)
    (A : CMatrix (TC.Dat k)) (v : LowOmegaOut P k κ → ℂ) :
    restrictPath0Control P S π ((outRegs P S κ).op1 a A *ᵥ v) =
      (psiRegs P k κ).op1 a A *ᵥ restrictPath0Control P S π v := by
  funext ⟨⟨⟨d, h⟩, z⟩, ref, env⟩
  by_cases ha : a = .out
  · subst ha
    have hL : ((outRegs P S κ).lens .out).get (((LC.orderCtrl π, S.lvl .zero h d), z), ref, env) =
        some d := S.data_lvl .zero h d
    have hR : ((psiRegs P k κ).lens .out).get (((d, h), z), ref, env) = some d := rfl
    change ((outRegs P S κ).op1 .out A *ᵥ v) (((LC.orderCtrl π, S.lvl .zero h d), z), ref, env) = _
    rw [show (outRegs P S κ).op1 .out A = ((outRegs P S κ).lens .out).op A from rfl,
      show (psiRegs P k κ).op1 .out A = ((psiRegs P k κ).lens .out).op A from rfl,
      lens_op_mulVec_of_get ((outRegs P S κ).lawful .out) hL,
      lens_op_mulVec_of_get ((psiRegs P k κ).lawful .out) hR]
    refine Finset.sum_congr rfl fun d' _ => ?_
    simp [restrictPath0Control, outRegs, psiRegs, outDataLens, psiOutLens, TC.Sectors.lens,
      TC.Lens.fst, TC.Lens.snd, TC.Lens.whole]
  · rw [show (outRegs P S κ).op1 a A =
        (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A from
          TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha A,
      show (psiRegs P k κ).op1 a A =
        (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ (refEnvRegs P.L k κ).op1 a A from
          TC.Regs.cfg_op1_of_ne_out _ _ _ _ ha A]
    simp only [restrictPath0Control, one_kron_mulVec_apply]

private theorem restrictPath0Control_op2_out_left (S : TC.Sectors k D) (π : Bool)
    {b : TC.Addr P.L} (hb : b ≠ .out) (B : CMatrix (TC.Dat k × TC.Dat k))
    (v : LowOmegaOut P k κ → ℂ) :
    restrictPath0Control P S π ((outRegs P S κ).op2 .out b B *ᵥ v) =
      (psiRegs P k κ).op2 .out b B *ᵥ restrictPath0Control P S π v := by
  funext ⟨⟨⟨d, h⟩, z⟩, ref, env⟩
  let q : LC.Ref k × LowEnv P k κ := (ref, env)
  let ωL : LowOmegaOut P k κ := (((LC.orderCtrl π, S.lvl .zero h d), z), q)
  let ωR : PsiCfg P k κ := (((d, h), z), q)
  have hgetL_b : ((outRegs P S κ).lens b).get ωL = ((refEnvRegs P.L k κ).lens b).get q := by
    show (TC.cfgLens (outDataLens P S) (refDataLens k) b).get ωL = _
    rw [TC.cfgLens_of_ne_out _ _ hb]; rfl
  have hgetR_b : ((psiRegs P k κ).lens b).get ωR = ((refEnvRegs P.L k κ).lens b).get q := by
    show (TC.cfgLens (psiOutLens P k) (refDataLens k) b).get ωR = _
    rw [TC.cfgLens_of_ne_out _ _ hb]; rfl
  have hgetL_out : ((outRegs P S κ).lens .out).get ωL = some d := S.data_lvl .zero h d
  have hgetR_out : ((psiRegs P k κ).lens .out).get ωR = some d := rfl
  change ((outRegs P S κ).op2 .out b B *ᵥ v) ωL =
    ((psiRegs P k κ).op2 .out b B *ᵥ restrictPath0Control P S π v) ωR
  cases hqb : ((refEnvRegs P.L k κ).lens b).get q with
  | none =>
    have hpL : (((outRegs P S κ).lens .out).pair ((outRegs P S κ).lens b)).get ωL = none := by
      simp [TC.Lens.pair, hgetL_out, hgetL_b, hqb]
    have hpR : (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens b)).get ωR = none := by
      simp [TC.Lens.pair, hgetR_out, hgetR_b, hqb]
    rw [show (outRegs P S κ).op2 .out b B =
          (((outRegs P S κ).lens .out).pair ((outRegs P S κ).lens b)).op B from rfl,
      show (psiRegs P k κ).op2 .out b B =
          (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens b)).op B from rfl,
      lens_op_mulVec_of_get_none _ hpL, lens_op_mulVec_of_get_none _ hpR]
  | some w =>
    have hpL : (((outRegs P S κ).lens .out).pair ((outRegs P S κ).lens b)).get ωL = some (d, w) := by
      simp [TC.Lens.pair, hgetL_out, hgetL_b, hqb]
    have hpR : (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens b)).get ωR = some (d, w) := by
      simp [TC.Lens.pair, hgetR_out, hgetR_b, hqb]
    rw [show (outRegs P S κ).op2 .out b B =
          (((outRegs P S κ).lens .out).pair ((outRegs P S κ).lens b)).op B from rfl,
      show (psiRegs P k κ).op2 .out b B =
          (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens b)).op B from rfl,
      lens_op_mulVec_of_get ((outRegs P S κ).pair_lawful hb.symm) hpL,
      lens_op_mulVec_of_get ((psiRegs P k κ).pair_lawful hb.symm) hpR]
    refine Finset.sum_congr rfl fun ⟨d', w'⟩ _ => ?_
    congr 1
    have hsetL : (((outRegs P S κ).lens .out).pair ((outRegs P S κ).lens b)).set ωL (d', w') =
        (((LC.orderCtrl π, S.lvl .zero h d'), z),
          ((refEnvRegs P.L k κ).lens b).set q w') := by
      simp only [TC.Lens.pair, hgetL_out, hgetL_b, hqb, Option.isSome_some, and_self, if_true]
      show ((outDataLens P S).set
          ((TC.cfgLens (outDataLens P S) (refDataLens k) b).set ωL w').1 d',
          ((TC.cfgLens (outDataLens P S) (refDataLens k) b).set ωL w').2) = _
      rw [TC.cfgLens_of_ne_out _ _ hb]
      simp [outDataLens, TC.Sectors.lens, TC.Lens.fst, TC.Lens.snd, ωL]; rfl
    have hsetR : (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens b)).set ωR (d', w') =
        (((d', h), z), ((refEnvRegs P.L k κ).lens b).set q w') := by
      simp only [TC.Lens.pair, hgetR_out, hgetR_b, hqb, Option.isSome_some, and_self, if_true]
      show ((psiOutLens P k).set
          ((TC.cfgLens (psiOutLens P k) (refDataLens k) b).set ωR w').1 d',
          ((TC.cfgLens (psiOutLens P k) (refDataLens k) b).set ωR w').2) = _
      rw [TC.cfgLens_of_ne_out _ _ hb]
      simp [psiOutLens, TC.Lens.fst, TC.Lens.snd, TC.Lens.whole, ωR]; rfl
    rw [hsetL, hsetR]
    rfl

/-- `restrictPath0Control` intertwines `outRegs.op2` with `psiRegs.op2` at every distinct pair of
addresses (in particular for `bellAt` and `swapAt`). -/
theorem restrictPath0Control_op2 (S : TC.Sectors k D) (π : Bool) {a b : TC.Addr P.L} (hab : a ≠ b)
    (B : CMatrix (TC.Dat k × TC.Dat k)) (v : LowOmegaOut P k κ → ℂ) :
    restrictPath0Control P S π ((outRegs P S κ).op2 a b B *ᵥ v) =
      (psiRegs P k κ).op2 a b B *ᵥ restrictPath0Control P S π v := by
  by_cases ha : a = .out
  · subst ha
    exact restrictPath0Control_op2_out_left P S π hab.symm B v
  · by_cases hb : b = .out
    · subst hb
      rw [(outRegs P S κ).op2_swap (Ne.symm ha) B, (psiRegs P k κ).op2_swap (Ne.symm ha) B]
      exact restrictPath0Control_op2_out_left P S π ha _ v
    · funext ⟨⟨⟨d, h⟩, z⟩, ref, env⟩
      rw [show (outRegs P S κ).op2 a b B =
            (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ (refEnvRegs P.L k κ).op2 a b B from
              TC.Regs.cfg_op2_of_ne_out _ _ _ _ ha hb B,
        show (psiRegs P k κ).op2 a b B =
            (1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ (refEnvRegs P.L k κ).op2 a b B from
              TC.Regs.cfg_op2_of_ne_out _ _ _ _ ha hb B]
      simp only [restrictPath0Control, one_kron_mulVec_apply]

/-- The squared norm of `ψ_π` equals the path-0, correct-control mass of `w_π` (linking directly to
`LCScore.circuit1_path0_mass_le`). -/
theorem normSq_ψ_eq_ctrlPath0Proj (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool)
    (θ : LC.Theta1 k κ) :
    ∑ ω : PsiCfg P k κ, ‖ψ P S pA ηA pB ηB r π θ ω‖ ^ 2 =
      ∑ ω : LowOmegaOut P k κ,
        ‖(LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (ctrlPath0ProjLow S (LC.orderCtrl π)) *ᵥ
            wLow P S pA ηA pB ηB r π θ) ω‖ ^ 2 := by
  have hact : ∀ (c : Fin 2) (x : Fin D) (z : P.Junk) (ref : LC.Ref k) (env : LowEnv P k κ),
      (LC.outRefOp P (LC.Lab1 k κ) (LC.Lab1 k κ) (ctrlPath0ProjLow S (LC.orderCtrl π)) *ᵥ
          wLow P S pA ηA pB ηB r π θ) (((c, x), z), ref, env) =
        if c = LC.orderCtrl π ∧ S.path x = some .zero then
          wLow P S pA ηA pB ηB r π θ (((c, x), z), ref, env)
        else 0 := by
    intro c x z ref env
    simp only [Matrix.mulVec, dotProduct, LC.outRefOp_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k)]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single ref]
          · rw [Finset.sum_eq_single env]
            · rcases S.lvl_or_unusedLvl x with ⟨px, h, d, rfl⟩ | ⟨j, rfl⟩
              · cases px <;> (
                  by_cases hc : c = LC.orderCtrl π
                  · simp [ctrlPath0ProjLow, Matrix.kroneckerMap_apply,
                      TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl, hc]
                  · simp [ctrlPath0ProjLow, Matrix.kroneckerMap_apply,
                      TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl, hc, Ne.symm hc])
              · simp [ctrlPath0ProjLow, Matrix.kroneckerMap_apply, TC.Sectors.pathProj]
            · intro env' _ henv'; simp [Ne.symm henv']
            · intro h0; exact absurd (Finset.mem_univ env) h0
          · intro ref' _ href'
            refine Finset.sum_eq_zero fun env' _ => ?_
            simp [ctrlPath0ProjLow, Matrix.kroneckerMap_apply, Ne.symm href']
          · intro h0; exact absurd (Finset.mem_univ ref) h0
        · intro z' _ hz'
          refine Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
          simp [Ne.symm hz']
        · intro h0; exact absurd (Finset.mem_univ z) h0
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
          Finset.sum_eq_zero fun env' _ => ?_
        have hpp : S.pathProj .zero x x' = 0 := by
          rcases S.lvl_or_unusedLvl x with ⟨px, h, d, rfl⟩ | ⟨j, rfl⟩
          · rcases S.lvl_or_unusedLvl x' with ⟨px', h', d', rfl⟩ | ⟨j', rfl⟩
            · have hne : ¬(px = px' ∧ h = h' ∧ d = d') := fun h' => hx' (by rw [h'.1, h'.2.1, h'.2.2])
              cases px <;> cases px' <;>
                simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.one_apply]
              intro hd hh; exact hne ⟨rfl, hh, hd⟩
            · simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_unusedLvl_right]
          · simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_unusedLvl_left]
        simp [ctrlPath0ProjLow, Matrix.kroneckerMap_apply, hpp]
      · intro h0; exact absurd (Finset.mem_univ x) h0
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun z' _ =>
        Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env' _ => ?_
      simp only [ctrlPath0ProjLow, Matrix.kroneckerMap_apply, Matrix.single_apply]
      split_ifs with h1 h2
      · exact absurd (h2.2.symm.trans h2.1) hc'
      · simp
      · simp
    · intro h0; exact absurd (Finset.mem_univ c) h0
  simp only [Fintype.sum_prod_type, hact]
  rw [Finset.sum_eq_single (LC.orderCtrl π)]
  · rw [S.sum_eq, TC.Path.sum_univ]
    simp only [TC.Sectors.path_lvl, TC.Sectors.path_unusedLvl, Option.some.injEq,
      reduceCtorEq, and_false, if_false, and_self, if_true, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
      ψ, restrictPath0Control]
    exact Finset.sum_comm
  · intro c' _ hc'; simp [hc']
  · intro h0; exact absurd (Finset.mem_univ _) h0

theorem continuous_ψ (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) :
    Continuous fun θ : LC.Theta1 k κ => ψ P S pA ηA pB ηB r π θ := by
  refine continuous_pi fun ⟨⟨⟨d, h⟩, z⟩, ref, env⟩ => ?_
  have hfn : (fun θ : LC.Theta1 k κ => ψ P S pA ηA pB ηB r π θ (((d, h), z), ref, env)) =
      fun θ => ∑ d' : TC.Dat k,
        star (((retPairLow π θ).get h : CMatrix (TC.Dat k)) d' d) *
          LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
            (((LC.orderCtrl π, S.lvl .zero h d'), z), ref, env) := by
    funext θ; exact ψ_apply P S pA ηA pB ηB r π θ d h z ref env
  rw [hfn]
  refine continuous_finsetSum_low _ fun d' _ => ?_
  have hrot : Continuous fun θ : LC.Theta1 k κ =>
      star (((retPairLow π θ).get h : CMatrix (TC.Dat k)) d' d) := by
    have hp : Continuous fun θ : LC.Theta1 k κ => (retPairLow π θ).get h := by
      cases π
      · exact LC.continuous_pair_get h |>.comp continuous_snd.snd
      · exact LC.continuous_pair_get h |>.comp continuous_snd.fst
    exact (continuous_subtype_val.comp hp |>.matrix_elem d' d).star
  have hfin : Continuous fun θ : LC.Theta1 k κ =>
      LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso (LC.basisInput S π)
        (((LC.orderCtrl π, S.lvl .zero h d'), z), ref, env) := by
    simp only [LC.final_def, LC.postOp_mulVec_apply]
    refine continuous_finsetSum_low _ fun y _ => continuous_const.mul ?_
    exact (continuous_apply (y, ref, env)).comp
      (continuous_history_low P S pA ηA pB ηB r (LC.basisInput S π) P.L)
  exact hrot.mul hfin

end Psi

/-! ### The Bell-bra tests `Γ_{st}` (Def B.3) and their factorization -/

section Gamma

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [DecidableEq κ]

variable (k κ) in
/-- First stage of `Γ_{st}` (`[L11]`(1)): selects a `C`-tagged return at slot `s`, applies the
normalized Bell bra `⟨Φ|_{F, O_s}`, and drops tag `s`, keeping `I_s` in the first coordinate of
`MidCfg`. -/
def braFO (s : Fin P.L) : Matrix (MidCfg P k κ) (PsiCfg P k κ) ℂ :=
  Matrix.of fun ω' ω =>
    if ω'.1.2 = (ω.1.1.2, ω.1.2) ∧ ω'.2.1 = ω.2.1 ∧ ω'.2.2 s = none ∧
        Function.update ω.2.2 s none = ω'.2.2 ∧
        ω.2.2 s = some (slotLab P s (.tagC ω'.1.1 ω.1.1.1)) then
      (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹
    else 0

variable (k κ) in
/-- Second stage of `Γ_{st}` (`[L11]`(3)): selects a `P`-tagged outward call at slot `t`, applies
the two normalized Bell bras `⟨Φ|_{I_s, O_t}` and `⟨Φ|_{R, I_t}` (one Bell bra of dimension `N`
with center `(R, I_s)` and partner `(I_t, O_t)`), and drops tag `t`. -/
def braPair (t : Fin P.L) : Matrix (RestCfg P k κ) (MidCfg P k κ) ℂ :=
  Matrix.of fun ω'' ω' =>
    if ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧ ω''.2.2 t = none ∧
        Function.update ω'.2.2 t none = ω''.2.2 ∧
        ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1)) then
      ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2
    else 0

variable (k κ) in
/-- Action of `M_R` on `R` and `M_I` on `I_s` in `MidCfg` (the center registers `(R, I_s)` of
`braPair`, used to push `D_R E_{I_s}ᵀ` past `braFO` in `[L11]` and `[L20]`). -/
def midCenterOp (M_R M_I : CMatrix (TC.Dat k)) : CMatrix (MidCfg P k κ) :=
  Matrix.of fun ω₁ ω₂ =>
    if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.1.2.2 = ω₂.2.1.2.2 ∧ ω₁.2.2 = ω₂.2.2 then
      M_R ω₁.2.1.2.1 ω₂.2.1.2.1 * M_I ω₁.1.1 ω₂.1.1
    else 0

variable (k κ) in
/-- **Def B.3 (`Γ_{st}`)**: selects a `C`-tagged return at slot `s` and a `P`-tagged outward call
at slot `t` (`s ≠ t`), applies the three normalized Bell bras on `(F, O_s)`, `(I_s, O_t)`,
`(R, I_t)`, and drops both tags (landing in `RestCfg`, independent of `s, t` so `Γ_{ts}` and
`Γ_{st}` share the same codomain).  Equals `0` when `s = t`. -/
def Γ (s t : Fin P.L) : Matrix (RestCfg P k κ) (PsiCfg P k κ) ℂ :=
  Matrix.of fun ω' ω =>
    if s ≠ t ∧ ω'.1 = (ω.1.1.2, ω.1.2) ∧ ω'.2.1 = (ω.2.1.1, ω.2.1.2.2) ∧
        ω'.2.2 s = none ∧ ω'.2.2 t = none ∧
        Function.update (Function.update ω.2.2 s none) t none = ω'.2.2 ∧
        isSlotTagC P s (ω.2.2 s) = true ∧ isSlotTagP P t (ω.2.2 t) = true ∧
        ((psiRegs P k κ).lens (Oreg s)).get ω = some ω.1.1.1 ∧
        ((psiRegs P k κ).lens (Ireg s)).get ω = ((psiRegs P k κ).lens (Oreg t)).get ω ∧
        ((psiRegs P k κ).lens (Ireg t)).get ω = some ω.2.1.2.1 then
      ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3
    else 0

@[simp] theorem Γ_self (s : Fin P.L) : Γ P k κ s s = 0 := by
  ext ω' ω
  simp [Γ]

variable [Fintype κ]

omit [Fintype κ] [DecidableEq κ] in
private theorem inField_get_slotLab (s : Fin P.L) (l : LC.Lab1 k κ) :
    (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get (slotLab P s l) =
      (LC.Lab1.inLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).get l := by
  cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum]

omit [Fintype κ] [DecidableEq κ] in
private theorem outField_get_slotLab (s : Fin P.L) (l : LC.Lab1 k κ) :
    (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).get (slotLab P s l) =
      (LC.Lab1.outLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).get l := by
  cases hs : P.pattern s <;> simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum]

private theorem env_eq_update_iff {L : ℕ} {α : Type*} [DecidableEq α] {s : Fin L}
    {env env' : Fin L → Option α} {x : α} (hs : env' s = none) :
    (Function.update env s none = env' ∧ env s = some x) ↔ env = Function.update env' s (some x) := by
  constructor
  · rintro ⟨hupd, hval⟩
    funext j
    by_cases hj : j = s
    · subst hj; simp [hval]
    · rw [Function.update_of_ne hj, ← hupd, Function.update_of_ne hj]
  · rintro rfl
    refine ⟨?_, Function.update_self s (some x) env'⟩
    rw [Function.update_idem, update_none_eq_self hs]

private theorem env_eq_update2_iff {L : ℕ} {α : Type*} [DecidableEq α] {s t : Fin L} (hst : s ≠ t)
    {env env' : Fin L → Option α} {x y : α} (hs : env' s = none) (ht : env' t = none) :
    (Function.update (Function.update env s none) t none = env' ∧ env s = some x ∧ env t = some y) ↔
      env = Function.update (Function.update env' s (some x)) t (some y) := by
  constructor
  · rintro ⟨hupd, hx, hy⟩
    funext j
    by_cases hjt : j = t
    · subst hjt; simp [hy]
    · rw [Function.update_of_ne hjt]
      by_cases hjs : j = s
      · subst hjs; simp [hx]
      · rw [Function.update_of_ne hjs, ← hupd, Function.update_of_ne hjt, Function.update_of_ne hjs]
  · rintro rfl
    refine ⟨?_, ?_, by simp⟩
    · funext j
      by_cases hjt : j = t
      · subst hjt; simp [ht]
      · rw [Function.update_of_ne hjt]
        by_cases hjs : j = s
        · subst hjs; simp [hs]
        · rw [Function.update_of_ne hjs, Function.update_of_ne hjt, Function.update_of_ne hjs]
    · rw [Function.update_of_ne hst, Function.update_self]

omit [Fintype κ] in
private theorem Γ_apply_eq (s t : Fin P.L) (ω' : RestCfg P k κ) (ω : PsiCfg P k κ) :
    Γ P k κ s t ω' ω =
      if s ≠ t ∧ ω'.1 = (ω.1.1.2, ω.1.2) ∧ ω'.2.1 = (ω.2.1.1, ω.2.1.2.2) ∧
          ω'.2.2 s = none ∧ ω'.2.2 t = none ∧
          ∃ u : TC.Dat k,
            ω.2.2 = Function.update
              (Function.update ω'.2.2 s (some (slotLab P s (.tagC u ω.1.1.1))))
              t (some (slotLab P t (.tagP ω.2.1.2.1 u))) then
        ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3
      else 0 := by
  unfold Γ
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hst, h1, h2, hs', ht', hupd, hC, hP, hOs, hIsOt, hIt⟩
    obtain ⟨u, a, hsu⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
    obtain ⟨i, u', htu⟩ := (isSlotTagP_eq_true_iff P t _).mp hP
    have hOs' : (LC.Lab1.outLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).get (.tagC u a) = some ω.1.1.1 := by
      simpa [psiRegs, hsu, outField_get_slotLab] using hOs
    have ha : a = ω.1.1.1 := Option.some.inj hOs'
    subst ha
    have hIt' : (LC.Lab1.inLens : TC.Lens (LC.Lab1 k κ) (TC.Dat k)).get (.tagP i u') = some ω.2.1.2.1 := by
      simpa [psiRegs, htu, inField_get_slotLab] using hIt
    have hi : i = ω.2.1.2.1 := Option.some.inj hIt'
    subst hi
    have hIsOt' : (some u : Option (TC.Dat k)) = some u' := by
      simpa [psiRegs, hsu, htu, inField_get_slotLab, outField_get_slotLab, LC.Lab1.inLens,
        LC.Lab1.outLens] using hIsOt
    have hu : u' = u := (Option.some.inj hIsOt').symm
    subst u'
    exact ⟨hst, h1, h2, hs', ht', u,
      (env_eq_update2_iff hst hs' ht').mp ⟨hupd, hsu, htu⟩⟩
  · rintro ⟨hst, h1, h2, hs', ht', u, henv⟩
    obtain ⟨hupd, hsu, htu⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
    refine ⟨hst, h1, h2, hs', ht', hupd,
      (isSlotTagC_eq_true_iff P s _).mpr ⟨u, ω.1.1.1, hsu⟩,
      (isSlotTagP_eq_true_iff P t _).mpr ⟨ω.2.1.2.1, u, htu⟩, ?_, ?_, ?_⟩
    · simp [psiRegs, hsu, outField_get_slotLab, LC.Lab1.outLens]
    · simp [psiRegs, hsu, htu, inField_get_slotLab, outField_get_slotLab,
        LC.Lab1.inLens, LC.Lab1.outLens]
    · simp [psiRegs, htu, inField_get_slotLab, LC.Lab1.inLens]

private theorem bellAt_mul_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) (M : CMatrix Ω) (ω₁ ω₂ : Ω) :
    (ℛ.bellAt a b * M) ω₁ ω₂ =
      match (ℛ.lens a).get ω₁, (ℛ.lens b).get ω₁ with
      | some v, some w =>
        if v = w then
          (2 ^ k : ℂ)⁻¹ * ∑ x : TC.Dat k,
            M (((ℛ.lens a).pair (ℛ.lens b)).set ω₁ (x, x)) ω₂
        else 0
      | _, _ => 0 := by
  have hp : ((ℛ.lens a).pair (ℛ.lens b)).Lawful := ℛ.pair_lawful hab
  cases ha : (ℛ.lens a).get ω₁ with
  | none =>
    have hnone : ((ℛ.lens a).pair (ℛ.lens b)).get ω₁ = none := by simp [TC.Lens.pair, ha]
    exact TC.Lens.op_mul_apply_of_get_eq_none hnone _ M ω₂
  | some v =>
    cases hb : (ℛ.lens b).get ω₁ with
    | none =>
      have hnone : ((ℛ.lens a).pair (ℛ.lens b)).get ω₁ = none := by simp [TC.Lens.pair, ha, hb]
      exact TC.Lens.op_mul_apply_of_get_eq_none hnone _ M ω₂
    | some w =>
      have hsome : ((ℛ.lens a).pair (ℛ.lens b)).get ω₁ = some (v, w) := by
        simp [TC.Lens.pair, ha, hb]
      rw [TC.Regs.bellAt, TC.Regs.op2, TC.Lens.op_mul_apply_of_get hp hsome]
      by_cases hvw : v = w
      · subst hvw
        dsimp only
        rw [if_pos rfl, Finset.mul_sum]
        have heq : ∑ x : TC.Dat k × TC.Dat k,
            LC.bellProj (TC.Dat k) (v, v) x *
              M (((ℛ.lens a).pair (ℛ.lens b)).set ω₁ x) ω₂ =
            ∑ x : TC.Dat k,
              (2 ^ k : ℂ)⁻¹ * M (((ℛ.lens a).pair (ℛ.lens b)).set ω₁ (x, x)) ω₂ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [LC.bellProj_apply]
          · intro y _ hy; simp [LC.bellProj_apply, Ne.symm hy]
          · intro h0; exact absurd (Finset.mem_univ x) h0
        exact heq
      · dsimp only
        rw [if_neg hvw]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [LC.bellProj_apply, hvw]

private theorem bellAt_apply_eq {Ω : Type*} [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (ω₁ ω₂ : Ω) :
    ℛ.bellAt a b ω₁ ω₂ =
      match (ℛ.lens a).get ω₁, (ℛ.lens b).get ω₁, (ℛ.lens a).get ω₂, (ℛ.lens b).get ω₂ with
      | some v₁, some w₁, some v₂, some w₂ =>
        if v₁ = w₁ ∧ v₂ = w₂ ∧ ((ℛ.lens a).pair (ℛ.lens b)).set ω₁ (v₂, w₂) = ω₂ then
          (2 ^ k : ℂ)⁻¹
        else 0
      | _, _, _, _ => 0 := by
  rw [TC.Regs.bellAt, TC.Regs.op2, TC.Lens.op_apply]
  cases ha1 : (ℛ.lens a).get ω₁ <;> cases hb1 : (ℛ.lens b).get ω₁ <;>
    cases ha2 : (ℛ.lens a).get ω₂ <;> cases hb2 : (ℛ.lens b).get ω₂ <;>
    simp [TC.Lens.link, TC.Lens.pair, ha1, hb1, ha2, hb2, LC.bellProj_apply]
  split_ifs <;> first
    | (exfalso; rename_i h1 h2; exact h1 (h2.2.1 ▸ h2.2.2))
    | simp_all

variable [Fintype κ]

/-- Action of `braFO s` on a vector: normalized Bell bra on `(F, O_s)` with `C`-tag dropped. -/
theorem braFO_mulVec_apply (s : Fin P.L) (v : PsiCfg P k κ → ℂ) (u : TC.Dat k) (h : Fin 2)
    (z : P.Junk) (ref : LC.Ref k) (env' : LowEnv P k κ) :
    (braFO P k κ s *ᵥ v) ((u, h, z), ref, env') =
      if env' s = none then
        (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
          ∑ a : TC.Dat k,
            v (((a, h), z), ref, Function.update env' s (some (slotLab P s (.tagC u a))))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, braFO, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k)]
  by_cases hs : env' s = none
  · rw [if_pos hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single ref]
        · rw [Finset.sum_eq_single (Function.update env' s (some (slotLab P s (.tagC u a))))]
          · obtain ⟨hupd, hval⟩ := (env_eq_update_iff (s := s) (x := slotLab P s (.tagC u a)) hs).mpr rfl
            simp [hs, hupd]
          · intro env _ henv
            rw [if_neg]
            · ring
            · intro hcond
              exact henv ((env_eq_update_iff hs).mp ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩)
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro ref' _ href'
          refine Finset.sum_eq_zero fun env _ => ?_
          simp [Ne.symm href']
        · intro h0; exact absurd (Finset.mem_univ ref) h0
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env _ => ?_
        simp [Ne.symm hz']
      · intro h0; exact absurd (Finset.mem_univ z) h0
    · intro h' _ hh'
      refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
        Finset.sum_eq_zero fun env _ => ?_
      simp [Ne.symm hh']
    · intro h0; exact absurd (Finset.mem_univ h) h0
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
      Finset.sum_eq_zero fun env _ => ?_
    simp [hs]

/-- Action of `braPair t` on a vector: normalized Bell bras on `(I_s, O_t)` and `(R, I_t)` with
`P`-tag dropped. -/
theorem braPair_mulVec_apply (t : Fin P.L) (x : MidCfg P k κ → ℂ) (h : Fin 2) (z : P.Junk)
    (c h' : Fin 2) (env'' : LowEnv P k κ) :
    (braPair P k κ t *ᵥ x) ((h, z), (c, h'), env'') =
      if env'' t = none then
        ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 *
          ∑ u : TC.Dat k, ∑ i : TC.Dat k,
            x ((u, h, z), (c, i, h'), Function.update env'' t (some (slotLab P t (.tagP i u))))
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, braPair, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases ht : env'' t = none
  · rw [if_pos ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single h']
          · rw [Finset.sum_eq_single (Function.update env'' t (some (slotLab P t (.tagP i u))))]
            · obtain ⟨hupd, hval⟩ := (env_eq_update_iff (s := t) (x := slotLab P t (.tagP i u)) ht).mpr rfl
              simp [ht, hupd]
            · intro env' _ henv'
              rw [if_neg]
              · ring
              · intro hcond
                exact henv' ((env_eq_update_iff ht).mp ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩)
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro h'' _ hh''
            refine Finset.sum_eq_zero fun env' _ => ?_
            simp [Ne.symm hh'']
          · intro h0; exact absurd (Finset.mem_univ h') h0
        · intro c' _ hc'
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h'' _ =>
            Finset.sum_eq_zero fun env' _ => ?_
          simp [Ne.symm hc']
        · intro h0; exact absurd (Finset.mem_univ c) h0
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env' _ => ?_
        simp [Ne.symm hz']
      · intro h0; exact absurd (Finset.mem_univ z) h0
    · intro h₁ _ hh₁
      refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h'' _ =>
        Finset.sum_eq_zero fun env' _ => ?_
      simp [Ne.symm hh₁]
    · intro h0; exact absurd (Finset.mem_univ h) h0
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h₁ _ =>
      Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h'' _ =>
      Finset.sum_eq_zero fun env' _ => ?_
    simp [ht]

/-- Two-stage factorization of `Γ_{st}` (`[L11]`, `[L20]`): `Γ_{st} = braPair_t ∘ braFO_s` for all
`s, t` (including `s = t`, where both sides are `0`). -/
theorem braPair_mul_braFO (s t : Fin P.L) :
    braPair P k κ t * braFO P k κ s = Γ P k κ s t := by
  ext ⟨⟨h, z⟩, ⟨c, h'⟩, env''⟩ ⟨⟨⟨a, h₁⟩, z₁⟩, ⟨c₁, i, h'₁⟩, env⟩
  rw [Matrix.mul_apply, Γ_apply_eq]
  simp only [braPair, braFO, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hst : s = t
  · subst hst
    rw [if_neg (by simp)]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h₂ _ =>
      Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun c₂ _ =>
      Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun h'₂ _ =>
      Finset.sum_eq_zero fun env' _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.2.2.1.symm.trans h1.2.2.2.2) (by simp)
    · ring
    · ring
    · ring
  · by_cases hcond : h = h₁ ∧ z = z₁ ∧ c = c₁ ∧ h' = h'₁ ∧ env'' s = none ∧ env'' t = none ∧
        ∃ u : TC.Dat k,
          env = Function.update
            (Function.update env'' s (some (slotLab P s (.tagC u a))))
            t (some (slotLab P t (.tagP i u)))
    · obtain ⟨rfl, rfl, rfl, rfl, hs'', ht'', u₀, rfl⟩ := hcond
      rw [if_pos ⟨hst, rfl, rfl, hs'', ht'', u₀, rfl⟩]
      let envMid : LowEnv P k κ := Function.update env'' t (some (slotLab P t (.tagP i u₀)))
      have hmid_upd_s : Function.update
          (Function.update (Function.update env'' s (some (slotLab P s (.tagC u₀ a))))
            t (some (slotLab P t (.tagP i u₀)))) s none = envMid := by
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [envMid, Function.update_of_ne (Ne.symm hst)]
        · by_cases hjs : j = s
          · subst hjs; simp [envMid, Function.update_of_ne hst, hs'']
          · simp [envMid, Function.update_of_ne hjt, Function.update_of_ne hjs]
      have hmid_s : envMid s = none := by
        simp [envMid, Function.update_of_ne hst, hs'']
      have hmid_t : envMid t = some (slotLab P t (.tagP i u₀)) := Function.update_self _ _ _
      have hmid_upd_t : Function.update envMid t none = env'' := by
        rw [Function.update_idem, update_none_eq_self ht'']
      have henv_s : Function.update
          (Function.update env'' s (some (slotLab P s (.tagC u₀ a))))
          t (some (slotLab P t (.tagP i u₀))) s = some (slotLab P s (.tagC u₀ a)) := by
        rw [Function.update_of_ne hst, Function.update_self]
      rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single z]
          · rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single h']
                · rw [Finset.sum_eq_single envMid]
                  · rw [if_pos ⟨rfl, rfl, ht'', hmid_upd_t, hmid_t⟩,
                      if_pos ⟨rfl, rfl, hmid_s, hmid_upd_s, henv_s⟩]
                    ring
                  · intro env' _ henv'
                    split_ifs with h1 h2
                    · exact absurd (h2.2.2.2.1.symm.trans hmid_upd_s) henv'
                    · ring
                    · ring
                    · ring
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro h'' _ hh''
                  refine Finset.sum_eq_zero fun env' _ => ?_
                  split_ifs with h1 h2
                  · exact absurd (congrArg (fun r => r.2.2) h2.2.1) hh''
                  · ring
                  · ring
                  · ring
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro i' _ hi'
                refine Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env' _ => ?_
                split_ifs with h1 h2
                · exact absurd (congrArg (fun r => r.2.1) h2.2.1) hi'
                · ring
                · ring
                · ring
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro c' _ hc'
              refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun h'' _ =>
                Finset.sum_eq_zero fun env' _ => ?_
              split_ifs with h1 h2
              · exact absurd (congrArg Prod.fst h2.2.1) hc'
              · ring
              · ring
              · ring
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro z' _ hz'
            refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun i' _ =>
              Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env' _ => ?_
            split_ifs with h1 h2
            · exact absurd (congrArg Prod.snd h1.1).symm hz'
            · ring
            · ring
            · ring
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro h'' _ hh''
          refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c' _ =>
            Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun h''' _ =>
            Finset.sum_eq_zero fun env' _ => ?_
          split_ifs with h1 h2
          · exact absurd (congrArg Prod.fst h1.1).symm hh''
          · ring
          · ring
          · ring
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun z' _ =>
          Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun i' _ =>
          Finset.sum_eq_zero fun h''' _ => Finset.sum_eq_zero fun env' _ => ?_
        split_ifs with h1 h2
        · have heq := slotLab_injective P s (Option.some.inj (h2.2.2.2.2.symm.trans henv_s))
          exact absurd (by injection heq) hu'
        · ring
        · ring
        · ring
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [if_neg (fun hc => hcond ⟨congrArg Prod.fst hc.2.1, congrArg Prod.snd hc.2.1,
        congrArg Prod.fst hc.2.2.1, congrArg Prod.snd hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
        hc.2.2.2.2.2⟩)]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h₂ _ =>
        Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun c₂ _ =>
        Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun h'₂ _ =>
        Finset.sum_eq_zero fun env' _ => ?_
      split_ifs with h1 h2
      · exfalso
        have h1' : h = h₂ ∧ z = z₂ := Prod.mk.inj h1.1
        have h2' : h₂ = h₁ ∧ z₂ = z₁ := Prod.mk.inj h2.1
        have hc' : c₂ = c₁ ∧ i₂ = i ∧ h'₂ = h'₁ := by
          simpa [Prod.mk.injEq] using h2.2.1
        have hcu : c = c₂ := congrArg Prod.fst h1.2.1
        have hhu : h' = h'₂ := congrArg Prod.snd h1.2.1
        have hupd1 : Function.update env' t none = env'' := h1.2.2.2.1
        have hupd2 : Function.update env s none = env' := h2.2.2.2.1
        have hs'' : env'' s = none := by
          rw [← hupd1, Function.update_of_ne hst, h2.2.2.1]
        have ht'' : env'' t = none := h1.2.2.1
        have hs_val : env s = some (slotLab P s (.tagC u a)) := h2.2.2.2.2
        have ht_val : env t = some (slotLab P t (.tagP i u)) := by
          rw [← hc'.2.1, ← h1.2.2.2.2, ← hupd2, Function.update_of_ne (Ne.symm hst)]
        have hupd_eq : Function.update (Function.update env s none) t none = env'' := by
          rw [hupd2, hupd1]
        exact hcond ⟨h1'.1.trans h2'.1, h1'.2.trans h2'.2,
          hcu.trans hc'.1, hhu.trans hc'.2.2, hs'', ht'', u,
          (env_eq_update2_iff hst hs'' ht'').mp ⟨hupd_eq, hs_val, ht_val⟩⟩
      · ring
      · ring
      · ring

/-- **Plan `Γ_eq_bellBras`** (Def B.3): `Γ_{st}` applies the three normalized Bell bras on
`(F, O_s)`, `(I_s, O_t)`, `(R, I_t)` on the `C`-tagged (`s`) and `P`-tagged (`t`) sector and drops
both tags. -/
theorem Γ_eq_bellBras (s t : Fin P.L) (v : PsiCfg P k κ → ℂ) (h : Fin 2) (z : P.Junk)
    (c h' : Fin 2) (env' : LowEnv P k κ) :
    (Γ P k κ s t *ᵥ v) ((h, z), (c, h'), env') =
      if s ≠ t ∧ env' s = none ∧ env' t = none then
        ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 *
          ∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ i : TC.Dat k,
            v (((a, h), z), (c, i, h'),
              Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                t (some (slotLab P t (.tagP i u))))
      else 0 := by
  rw [← braPair_mul_braFO P s t, ← Matrix.mulVec_mulVec, braPair_mulVec_apply]
  by_cases hst : s = t
  · subst hst
    simp only [ne_eq, not_true_eq_false, false_and, if_false]
    split_ifs with ht
    · suffices h0 : ∑ u : TC.Dat k, ∑ i : TC.Dat k,
          (braFO P k κ s *ᵥ v) ((u, h, z), (c, i, h'),
            Function.update env' s (some (slotLab P s (.tagP i u)))) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i _ => ?_
      rw [braFO_mulVec_apply, if_neg (by simp)]
    · rfl
  · by_cases hs : env' s = none <;> by_cases ht : env' t = none
    · rw [if_pos ht, if_pos ⟨hst, hs, ht⟩]
      have hterm : ∀ u i : TC.Dat k,
          (braFO P k κ s *ᵥ v) ((u, h, z), (c, i, h'),
            Function.update env' t (some (slotLab P t (.tagP i u)))) =
          (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ *
            ∑ a : TC.Dat k,
              v (((a, h), z), (c, i, h'),
                Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i u)))) := by
        intro u i
        rw [braFO_mulVec_apply, if_pos (by rw [Function.update_of_ne hst, hs])]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Function.update_comm (Ne.symm hst)]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← mul_assoc, show ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 by ring]
      congr 1
      calc ∑ u : TC.Dat k, ∑ i : TC.Dat k, ∑ a : TC.Dat k,
            v (((a, h), z), (c, i, h'),
              Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                t (some (slotLab P t (.tagP i u))))
          = ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ i : TC.Dat k,
            v (((a, h), z), (c, i, h'),
              Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                t (some (slotLab P t (.tagP i u)))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ i : TC.Dat k,
            v (((a, h), z), (c, i, h'),
              Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                t (some (slotLab P t (.tagP i u)))) := Finset.sum_comm
    · rw [if_neg ht, if_neg (by simp [ht])]
    · rw [if_pos ht, if_neg (by simp [hs])]
      suffices h0 : ∑ u : TC.Dat k, ∑ i : TC.Dat k,
          (braFO P k κ s *ᵥ v) ((u, h, z), (c, i, h'),
            Function.update env' t (some (slotLab P t (.tagP i u)))) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i _ => ?_
      rw [braFO_mulVec_apply, if_neg (by rw [Function.update_of_ne hst]; simp [hs])]
    · rw [if_neg ht, if_neg (by simp [hs])]

/-- Gram matrix of `braFO s`: `Q_s = Π^C_s Φ_{F, O_s}`. -/
theorem braFO_conjTranspose_mul_braFO (s : Fin P.L) :
    (braFO P k κ s)ᴴ * braFO P k κ s =
      tagCProj P k κ s * (psiRegs P k κ).bellAt .out (Oreg s) := by
  have hsq : star (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ =
      (2 ^ k : ℂ)⁻¹ := by
    rw [star_inv_sqrt_mul_low (pow_nonneg zero_le_two k), Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  ext ⟨⟨⟨a₁, h₁⟩, z₁⟩, ref₁, env₁⟩ ⟨⟨⟨a₂, h₂⟩, z₂⟩, ref₂, env₂⟩
  rw [Matrix.mul_apply, tagCProj, Matrix.diagonal_mul, bellAt_apply_eq]
  simp only [Matrix.conjTranspose_apply, braFO, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := TC.Dat k), Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := P.Junk),
    Fintype.sum_prod_type (α₁ := LC.Ref k)]
  by_cases hC₁ : isSlotTagC P s (env₁ s) = true
  · rw [if_pos hC₁, one_mul]
    obtain ⟨u₁, a₁', hsu₁⟩ := (isSlotTagC_eq_true_iff P s _).mp hC₁
    have hO₁ : ((psiRegs P k κ).lens (Oreg s)).get (((a₁, h₁), z₁), ref₁, env₁) = some a₁' := by
      simp [psiRegs, hsu₁, outField_get_slotLab, LC.Lab1.outLens]
    rw [show ((psiRegs P k κ).lens .out).get (((a₁, h₁), z₁), ref₁, env₁) = some a₁ from rfl,
      hO₁, show ((psiRegs P k κ).lens .out).get (((a₂, h₂), z₂), ref₂, env₂) = some a₂ from rfl]
    by_cases hmatch : a₁ = a₁' ∧ h₁ = h₂ ∧ z₁ = z₂ ∧ ref₁ = ref₂ ∧
        env₂ = Function.update env₁ s (some (slotLab P s (.tagC u₁ a₂)))
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmatch
      have hO₂ : ((psiRegs P k κ).lens (Oreg s)).get
          (((a₂, h₁), z₁), ref₁, Function.update env₁ s (some (slotLab P s (.tagC u₁ a₂)))) =
          some a₂ := by
        simp [psiRegs, outField_get_slotLab, LC.Lab1.outLens]
      rw [hO₂]
      have hset : (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens (Oreg s))).set
          (((a₁, h₁), z₁), ref₁, env₁) (a₂, a₂) =
          (((a₂, h₁), z₁), ref₁, Function.update env₁ s (some (slotLab P s (.tagC u₁ a₂)))) := by
        simp [TC.Lens.pair, psiRegs, psiOutLens, TC.Lens.fst, TC.Lens.whole,
          hsu₁, outField_get_slotLab, LC.Lab1.outLens]
        cases hs : P.pattern s <;>
          simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
      dsimp only
      rw [hset, if_pos ⟨rfl, rfl, rfl⟩]
      let env' := Function.update env₁ s none
      have hupd₁ : Function.update env₁ s none = env' := rfl
      have hupd₂ : Function.update (Function.update env₁ s (some (slotLab P s (.tagC u₁ a₂))))
          s none = env' := by rw [Function.update_idem]
      have hs' : env' s = none := Function.update_self _ _ _
      rw [Finset.sum_eq_single u₁]
      · rw [Finset.sum_eq_single h₁]
        · rw [Finset.sum_eq_single z₁]
          · rw [Finset.sum_eq_single ref₁]
            · rw [Finset.sum_eq_single env']
              · rw [if_pos ⟨rfl, rfl, hs', hupd₁, hsu₁⟩,
                  if_pos ⟨rfl, rfl, hs', hupd₂, Function.update_self _ _ _⟩, hsq]
              · intro env _ henv
                split_ifs with h1 h2
                · exact absurd (h1.2.2.2.1.symm.trans hupd₁) henv
                · simp
                · simp
                · simp
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro ref' _ href'
              refine Finset.sum_eq_zero fun env _ => ?_
              split_ifs with h1 h2
              · exact absurd h1.2.1 href'
              · simp
              · simp
              · simp
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro z' _ hz'
            refine Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env _ => ?_
            split_ifs with h1 h2
            · exact absurd (congrArg Prod.snd h1.1) hz'
            · simp
            · simp
            · simp
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro h' _ hh'
          refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
            Finset.sum_eq_zero fun env _ => ?_
          split_ifs with h1 h2
          · exact absurd (congrArg Prod.fst h1.1) hh'
          · simp
          · simp
          · simp
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro u _ hu
        refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun z' _ =>
          Finset.sum_eq_zero fun ref' _ => Finset.sum_eq_zero fun env _ => ?_
        split_ifs with h1 h2
        · have heq := slotLab_injective P s (Option.some.inj (h1.2.2.2.2.symm.trans hsu₁))
          exact absurd (by injection heq) hu
        · simp
        · simp
        · simp
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hRHS : (match ((psiRegs P k κ).lens (Oreg s)).get (((a₂, h₂), z₂), ref₂, env₂) with
          | some w₂ =>
            if a₁ = a₁' ∧ a₂ = w₂ ∧
                (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens (Oreg s))).set
                  (((a₁, h₁), z₁), ref₁, env₁) (a₂, w₂) = (((a₂, h₂), z₂), ref₂, env₂) then
              (2 ^ k : ℂ)⁻¹
            else 0
          | none => 0) = 0 := by
        cases hO₂ : ((psiRegs P k κ).lens (Oreg s)).get (((a₂, h₂), z₂), ref₂, env₂) with
        | none => rfl
        | some w₂ =>
          dsimp only
          rw [if_neg]
          rintro ⟨ha1, ha2, hset⟩
          apply hmatch
          have hset' : (((a₂, h₁), z₁), ref₁,
              Function.update env₁ s (some (slotLab P s (.tagC u₁ w₂)))) =
              (((a₂, h₂), z₂), ref₂, env₂) := by
            convert hset using 1
            simp [TC.Lens.pair, psiRegs, psiOutLens, TC.Lens.fst, TC.Lens.whole,
              hsu₁, outField_get_slotLab, LC.Lab1.outLens]
            cases hs : P.pattern s <;>
              simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
          have h1 := Prod.mk.inj hset'
          have h2 := Prod.mk.inj h1.1
          have h3 := Prod.mk.inj h2.1
          have h4 := Prod.mk.inj h1.2
          exact ⟨ha1, h3.2, h2.2, h4.1, by rw [← h4.2, ha2]⟩
      refine Eq.trans ?_ (Eq.symm (by
        cases hO₂ : ((psiRegs P k κ).lens (Oreg s)).get (((a₂, h₂), z₂), ref₂, env₂)
        · rfl
        · simpa [hO₂] using hRHS))
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h' _ =>
        Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
        Finset.sum_eq_zero fun env _ => ?_
      split_ifs with h1 h2
      · exfalso
        apply hmatch
        have heq1 := slotLab_injective P s (Option.some.inj (h1.2.2.2.2.symm.trans hsu₁))
        have hu1 : u = u₁ := by injection heq1
        have ha1 : a₁ = a₁' := by injection heq1
        subst hu1
        refine ⟨ha1, (congrArg Prod.fst h1.1).symm.trans (congrArg Prod.fst h2.1),
          (congrArg Prod.snd h1.1).symm.trans (congrArg Prod.snd h2.1),
          h1.2.1.symm.trans h2.2.1, ?_⟩
        have hupd2 := (env_eq_update_iff h1.2.2.1).mp ⟨h2.2.2.2.1, h2.2.2.2.2⟩
        rw [hupd2, ← h1.2.2.2.1, Function.update_idem]
      · simp
      · simp
      · simp
  · rw [if_neg hC₁, zero_mul]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun ref' _ =>
      Finset.sum_eq_zero fun env _ => ?_
    split_ifs with h1 h2
    · exact absurd ((isSlotTagC_eq_true_iff P s _).mpr ⟨u, a₁, h1.2.2.2.2⟩) hC₁
    · simp
    · simp
    · simp

/-- Gram matrix of `Γ_{st}` (`s ≠ t`): product of the two tag projectors and the three commuting
Bell projectors `Q_s = Φ_{F, O_s}`, `P_{st} = Φ_{I_s, O_t}`, `L_t = Φ_{R, I_t}`. -/
theorem Γ_conjTranspose_mul_Γ {s t : Fin P.L} (hst : s ≠ t) :
    (Γ P k κ s t)ᴴ * Γ P k κ s t =
      tagCProj P k κ s * tagPProj P k κ t *
        (psiRegs P k κ).bellAt .out (Oreg s) *
        (psiRegs P k κ).bellAt (Ireg s) (Oreg t) *
        (psiRegs P k κ).bellAt .ref (Ireg t) := by
  have hsq3 : star (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) *
      (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) = ((2 ^ k : ℂ)⁻¹) ^ 3 := by
    rw [star_pow, ← mul_pow, star_inv_sqrt_mul_low (pow_nonneg zero_le_two k),
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  ext ω₁ ω₂
  obtain ⟨⟨⟨a₁, h₁⟩, z₁⟩, ⟨c₁, i₁, h'₁⟩, env₁⟩ := ω₁
  obtain ⟨⟨⟨a₂, h₂⟩, z₂⟩, ⟨c₂, i₂, h'₂⟩, env₂⟩ := ω₂
  have hRHS_assoc :
      (tagCProj P k κ s * tagPProj P k κ t *
        (psiRegs P k κ).bellAt .out (Oreg s) *
        (psiRegs P k κ).bellAt (Ireg s) (Oreg t) *
        (psiRegs P k κ).bellAt .ref (Ireg t))
        (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) (((a₂, h₂), z₂), (c₂, i₂, h'₂), env₂) =
      (tagCProj P k κ s * (tagPProj P k κ t *
        ((psiRegs P k κ).bellAt .out (Oreg s) *
          ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) *
            (psiRegs P k κ).bellAt .ref (Ireg t)))))
        (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) (((a₂, h₂), z₂), (c₂, i₂, h'₂), env₂) := by
    simp only [Matrix.mul_assoc]
  rw [hRHS_assoc, tagCProj, Matrix.diagonal_mul, tagPProj, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Γ_apply_eq, Fintype.sum_prod_type]
  by_cases hC₁ : isSlotTagC P s (env₁ s) = true
  · by_cases hP₁ : isSlotTagP P t (env₁ t) = true
    · rw [if_pos hC₁, if_pos hP₁, one_mul, one_mul]
      obtain ⟨u₁, a₁', hsu₁⟩ := (isSlotTagC_eq_true_iff P s _).mp hC₁
      obtain ⟨i₁', u₁', htu₁⟩ := (isSlotTagP_eq_true_iff P t _).mp hP₁
      rw [bellAt_mul_apply (psiRegs P k κ) (out_ne_Oreg s)]
      have hF₁ : ((psiRegs P k κ).lens .out).get (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) = some a₁ := rfl
      have hOs₁ : ((psiRegs P k κ).lens (Oreg s)).get (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) = some a₁' := by
        simp [psiRegs, hsu₁, outField_get_slotLab, LC.Lab1.outLens]
      rw [hF₁, hOs₁]
      by_cases hmatch : a₁ = a₁' ∧ u₁ = u₁' ∧ i₁ = i₁' ∧ h₁ = h₂ ∧ z₁ = z₂ ∧ c₁ = c₂ ∧ h'₁ = h'₂ ∧
          ∃ u₂ : TC.Dat k,
            env₂ = Function.update (Function.update env₁ s (some (slotLab P s (.tagC u₂ a₂))))
              t (some (slotLab P t (.tagP i₂ u₂)))
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, u₂, rfl⟩ := hmatch
        have hLHS : ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env' : LowEnv P k κ,
            star (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧
                env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, env₁ = Function.update
                  (Function.update env' s (some (slotLab P s (.tagC u a₁))))
                  t (some (slotLab P t (.tagP i₁ u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) *
            (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧
                env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, Function.update
                  (Function.update env₁ s (some (slotLab P s (.tagC u₂ a₂))))
                  t (some (slotLab P t (.tagP i₂ u₂))) = Function.update
                  (Function.update env' s (some (slotLab P s (.tagC u a₂))))
                  t (some (slotLab P t (.tagP i₂ u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) = ((2 ^ k : ℂ)⁻¹) ^ 3 := by
          let env₀ := Function.update (Function.update env₁ s none) t none
          have hs₀ : env₀ s = none := by simp [env₀, Function.update_of_ne hst]
          have ht₀ : env₀ t = none := by simp [env₀]
          have henv₁_eq : env₁ = Function.update
              (Function.update env₀ s (some (slotLab P s (.tagC u₁ a₁))))
              t (some (slotLab P t (.tagP i₁ u₁))) :=
            (env_eq_update2_iff hst hs₀ ht₀).mp ⟨rfl, hsu₁, htu₁⟩
          have henv₂_eq : Function.update
              (Function.update env₁ s (some (slotLab P s (.tagC u₂ a₂))))
              t (some (slotLab P t (.tagP i₂ u₂))) =
              Function.update (Function.update env₀ s (some (slotLab P s (.tagC u₂ a₂))))
                t (some (slotLab P t (.tagP i₂ u₂))) := by
            funext j
            by_cases hjt : j = t
            · subst hjt; simp
            · by_cases hjs : j = s
              · subst hjs; simp [Function.update_of_ne hst]
              · simp [env₀, Function.update_of_ne hjt, Function.update_of_ne hjs]
          rw [Finset.sum_eq_single h₁]
          · rw [Finset.sum_eq_single z₁]
            · rw [Finset.sum_eq_single c₁]
              · rw [Finset.sum_eq_single h'₁]
                · rw [Finset.sum_eq_single env₀]
                  · rw [if_pos ⟨hst, rfl, rfl, hs₀, ht₀, u₁, henv₁_eq⟩,
                      if_pos ⟨hst, rfl, rfl, hs₀, ht₀, u₂, henv₂_eq⟩, hsq3]
                  · intro env' _ henv'
                    split_ifs with h1 _
                    · obtain ⟨u, hu⟩ := h1.2.2.2.2.2
                      have := ((env_eq_update2_iff hst h1.2.2.2.1 h1.2.2.2.2.1).mpr hu).1
                      exact absurd this.symm henv'
                    · simp
                    · simp
                    · simp
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro h' _ hh'; simp [hh']
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro c _ hc; simp [hc]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro z _ hz; simp [hz]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro h _ hh; simp [hh]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [hLHS]
        dsimp only
        rw [if_pos rfl]
        have hset1 : ∀ x : TC.Dat k,
            (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens (Oreg s))).set
              (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) (x, x) =
            (((x, h₁), z₁), (c₁, i₁, h'₁),
              Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) := by
          intro x
          simp [TC.Lens.pair, psiRegs, psiOutLens, TC.Lens.fst, TC.Lens.whole,
            hsu₁, outField_get_slotLab, LC.Lab1.outLens]
          cases hs : P.pattern s <;>
            simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
        have hset2 : ∀ x y : TC.Dat k,
            (((psiRegs P k κ).lens (Ireg s)).pair ((psiRegs P k κ).lens (Oreg t))).set
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) (y, y) =
            (((x, h₁), z₁), (c₁, i₁, h'₁),
              Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                t (some (slotLab P t (.tagP i₁ y)))) := by
          intro x y
          have hIs : ((psiRegs P k κ).lens (Ireg s)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁ := by
            simp [psiRegs, inField_get_slotLab, LC.Lab1.inLens]
          have hOt : ((psiRegs P k κ).lens (Oreg t)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁ := by
            simp [psiRegs, Function.update_of_ne hst.symm, htu₁, outField_get_slotLab, LC.Lab1.outLens]
          simp only [TC.Lens.pair, hIs, hOt, Option.isSome_some, and_self, if_true]
          simp only [psiRegs, TC.Regs.cfg_set_slotIn, TC.Regs.cfg_set_slotOut,
            Function.update_of_ne hst.symm, htu₁, Option.map_some]
          congr 1; congr 1
          have hmap1 : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
              (slotLab P t (.tagP i₁ u₁)) y = slotLab P t (.tagP i₁ y) := by
            cases ht : P.pattern t <;>
              simp [slotLab, ht, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
          have hmap2 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
              (slotLab P s (.tagC u₁ x)) y = slotLab P s (.tagC y x) := by
            cases hs : P.pattern s <;>
              simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
          rw [hmap1, Function.update_comm hst.symm, Function.update_of_ne hst, Function.update_self,
            Option.map_some, hmap2, Function.update_idem, Function.update_comm hst]
        have hstep3 : ∀ x y : TC.Dat k,
            (psiRegs P k κ).bellAt .ref (Ireg t)
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                  t (some (slotLab P t (.tagP i₁ y))))
              (((a₂, h₁), z₁), (c₁, i₂, h'₁),
                Function.update (Function.update env₁ s (some (slotLab P s (.tagC u₂ a₂))))
                  t (some (slotLab P t (.tagP i₂ u₂)))) =
            if x = a₂ ∧ y = u₂ then (2 ^ k : ℂ)⁻¹ else 0 := by
          intro x y
          rw [bellAt_apply_eq]
          simp only [psiRegs, TC.Regs.cfg_get_ref, TC.Regs.cfg_get_slotIn, refDataLens_get,
            Function.update_self, Option.bind_some, inField_get_slotLab, LC.Lab1.inLens,
            true_and]
          have hset3 : (((psiRegs P k κ).lens .ref).pair ((psiRegs P k κ).lens (Ireg t))).set
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                  t (some (slotLab P t (.tagP i₁ y)))) (i₂, i₂) =
              (((x, h₁), z₁), (c₁, i₂, h'₁),
                Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                  t (some (slotLab P t (.tagP i₂ y)))) := by
            simp only [TC.Lens.pair, psiRegs, TC.Regs.cfg_get_ref, TC.Regs.cfg_get_slotIn,
              refDataLens_get, Function.update_self, Option.bind_some, inField_get_slotLab,
              LC.Lab1.inLens, Option.isSome_some, and_self, if_true, TC.Regs.cfg_set_ref,
              TC.Regs.cfg_set_slotIn, refDataLens_set, Option.map_some, Function.update_idem]
            congr 1; congr 1
            cases ht : P.pattern t <;>
              simp [slotLab, ht, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
          dsimp only [psiRegs] at hset3
          rw [hset3]
          by_cases hxy : x = a₂ ∧ y = u₂
          · obtain ⟨rfl, rfl⟩ := hxy
            simp
          · rw [if_neg hxy, if_neg]
            intro heq
            apply hxy
            have hx : x = a₂ := congrArg (fun ω => ω.1.1.1) heq
            have henv := congrArg (fun ω => ω.2.2 s) heq
            simp only [Function.update_of_ne hst, Function.update_self, Option.some.injEq] at henv
            have hcy := slotLab_injective P s henv
            exact ⟨hx, by injection hcy⟩
        simp_rw [hset1]
        have hmid : ∀ x : TC.Dat k,
            ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (psiRegs P k κ).bellAt .ref (Ireg t))
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x))))
              (((a₂, h₁), z₁), (c₁, i₂, h'₁),
                Function.update (Function.update env₁ s (some (slotLab P s (.tagC u₂ a₂))))
                  t (some (slotLab P t (.tagP i₂ u₂)))) =
            if x = a₂ then (2 ^ k : ℂ)⁻¹ * (2 ^ k : ℂ)⁻¹ else 0 := by
          intro x
          rw [bellAt_mul_apply (psiRegs P k κ) (Ireg_ne_Oreg s t)]
          have hIs : ((psiRegs P k κ).lens (Ireg s)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁ := by
            simp [psiRegs, inField_get_slotLab, LC.Lab1.inLens]
          have hOt : ((psiRegs P k κ).lens (Oreg t)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁ := by
            simp [psiRegs, Function.update_of_ne hst.symm, htu₁, outField_get_slotLab, LC.Lab1.outLens]
          rw [hIs, hOt]
          dsimp only
          rw [if_pos rfl]
          simp_rw [hset2, hstep3]
          by_cases hx : x = a₂
          · subst hx
            rw [if_pos rfl, Finset.sum_eq_single u₂]
            · simp
            · intro y _ hy; simp [hy]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · rw [if_neg hx]
            simp [hx]
        simp_rw [hmid]
        rw [Finset.sum_eq_single a₂]
        · simp [pow_succ, mul_assoc]
        · intro x _ hx; simp [hx]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · have hLHS : ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env' : LowEnv P k κ,
            star (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧
                env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, env₁ = Function.update
                  (Function.update env' s (some (slotLab P s (.tagC u a₁))))
                  t (some (slotLab P t (.tagP i₁ u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) *
            (if s ≠ t ∧ (h, z) = (h₂, z₂) ∧ (c, h') = (c₂, h'₂) ∧
                env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, env₂ = Function.update
                  (Function.update env' s (some (slotLab P s (.tagC u a₂))))
                  t (some (slotLab P t (.tagP i₂ u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) = 0 := by
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun z _ =>
            Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun h' _ =>
            Finset.sum_eq_zero fun env' _ => ?_
          split_ifs with h1 h2
          · exfalso
            apply hmatch
            obtain ⟨u, hu1⟩ := h1.2.2.2.2.2
            obtain ⟨u₂, hu2⟩ := h2.2.2.2.2.2
            have h1e := (env_eq_update2_iff hst h1.2.2.2.1 h1.2.2.2.2.1).mpr hu1
            have h2e := (env_eq_update2_iff hst h2.2.2.2.1 h2.2.2.2.2.1).mpr hu2
            have hce := slotLab_injective P s (Option.some.inj (h1e.2.1.symm.trans hsu₁))
            have hpe := slotLab_injective P t (Option.some.inj (h1e.2.2.symm.trans htu₁))
            have hu_eq : u = u₁ := by injection hce
            have ha_eq : a₁ = a₁' := by injection hce
            have hi_eq : i₁ = i₁' := by injection hpe
            have hu'_eq : u = u₁' := by injection hpe
            refine ⟨ha_eq, hu_eq.symm.trans hu'_eq, hi_eq,
              (congrArg Prod.fst h1.2.1).symm.trans (congrArg Prod.fst h2.2.1),
              (congrArg Prod.snd h1.2.1).symm.trans (congrArg Prod.snd h2.2.1),
              (congrArg Prod.fst h1.2.2.1).symm.trans (congrArg Prod.fst h2.2.2.1),
              (congrArg Prod.snd h1.2.2.1).symm.trans (congrArg Prod.snd h2.2.2.1), u₂, ?_⟩
            funext j
            by_cases hjt : j = t
            · subst hjt; simp [h2e.2.2]
            · by_cases hjs : j = s
              · subst hjs; simp [Function.update_of_ne hst, h2e.2.1]
              · have := congrFun (h2e.1.trans h1e.1.symm) j
                simpa [Function.update_of_ne hjt, Function.update_of_ne hjs] using this
          · simp
          · simp
          · simp
        rw [hLHS]
        symm
        by_cases ha1 : a₁ = a₁'
        · subst ha1
          dsimp only
          rw [if_pos rfl]
          have hset1 : ∀ x : TC.Dat k,
              (((psiRegs P k κ).lens .out).pair ((psiRegs P k κ).lens (Oreg s))).set
                (((a₁, h₁), z₁), (c₁, i₁, h'₁), env₁) (x, x) =
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) := by
            intro x
            simp [TC.Lens.pair, psiRegs, psiOutLens, TC.Lens.fst, TC.Lens.whole,
              hsu₁, outField_get_slotLab, LC.Lab1.outLens]
            cases hs : P.pattern s <;>
              simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
          suffices h0 : ∀ x : TC.Dat k,
              ((psiRegs P k κ).bellAt (Ireg s) (Oreg t) * (psiRegs P k κ).bellAt .ref (Ireg t))
                (((x, h₁), z₁), (c₁, i₁, h'₁),
                  Function.update env₁ s (some (slotLab P s (.tagC u₁ x))))
                (((a₂, h₂), z₂), (c₂, i₂, h'₂), env₂) = 0 by
            simp_rw [hset1, h0, Finset.sum_const_zero, mul_zero]
          intro x
          rw [bellAt_mul_apply (psiRegs P k κ) (Ireg_ne_Oreg s t)]
          have hIs : ((psiRegs P k κ).lens (Ireg s)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁ := by
            simp [psiRegs, inField_get_slotLab, LC.Lab1.inLens]
          have hOt : ((psiRegs P k κ).lens (Oreg t)).get
              (((x, h₁), z₁), (c₁, i₁, h'₁),
                Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) = some u₁' := by
            simp [psiRegs, Function.update_of_ne hst.symm, htu₁, outField_get_slotLab, LC.Lab1.outLens]
          rw [hIs, hOt]
          by_cases hu1 : u₁ = u₁'
          · subst hu1
            dsimp only
            rw [if_pos rfl]
            suffices h3 : ∀ y : TC.Dat k,
                (psiRegs P k κ).bellAt .ref (Ireg t)
                  ((((psiRegs P k κ).lens (Ireg s)).pair ((psiRegs P k κ).lens (Oreg t))).set
                    (((x, h₁), z₁), (c₁, i₁, h'₁),
                      Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) (y, y))
                  (((a₂, h₂), z₂), (c₂, i₂, h'₂), env₂) = 0 by
              simp_rw [h3, Finset.sum_const_zero, mul_zero]
            intro y
            have hset2 : (((psiRegs P k κ).lens (Ireg s)).pair ((psiRegs P k κ).lens (Oreg t))).set
                (((x, h₁), z₁), (c₁, i₁, h'₁),
                  Function.update env₁ s (some (slotLab P s (.tagC u₁ x)))) (y, y) =
                (((x, h₁), z₁), (c₁, i₁, h'₁),
                  Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                    t (some (slotLab P t (.tagP i₁' y)))) := by
              dsimp only [psiRegs] at hIs hOt
              simp only [TC.Lens.pair, hIs, hOt, Option.isSome_some, and_self, if_true,
                psiRegs, TC.Regs.cfg_set_slotIn, TC.Regs.cfg_set_slotOut,
                Function.update_of_ne hst.symm, htu₁, Option.map_some]
              congr 1; congr 1
              have hmap1 : (TC.HasData.outField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
                  (slotLab P t (.tagP i₁' u₁)) y = slotLab P t (.tagP i₁' y) := by
                cases ht : P.pattern t <;>
                  simp [slotLab, ht, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
              have hmap2 : (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).set
                  (slotLab P s (.tagC u₁ x)) y = slotLab P s (.tagC y x) := by
                cases hs : P.pattern s <;>
                  simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
              rw [hmap1, Function.update_comm hst.symm, Function.update_of_ne hst,
                Function.update_self, Option.map_some, hmap2, Function.update_idem,
                Function.update_comm hst]
            rw [hset2, bellAt_apply_eq]
            simp only [psiRegs, TC.Regs.cfg_get_ref, TC.Regs.cfg_get_slotIn, refDataLens_get,
              Function.update_self, Option.bind_some, inField_get_slotLab, LC.Lab1.inLens]
            cases hIt₂ : (env₂ t).bind (TC.HasData.inField (k := k)).get with
            | none => rfl
            | some w₂ =>
              by_cases hi1 : i₁ = i₁'
              · subst hi1
                dsimp only
                rw [if_neg]
                rintro ⟨_, hw2, hset3⟩
                apply hmatch
                have hset3' : (((x, h₁), z₁), (c₁, i₂, h'₁),
                    Function.update (Function.update env₁ s (some (slotLab P s (.tagC y x))))
                      t (some (slotLab P t (.tagP i₂ y)))) =
                    (((a₂, h₂), z₂), (c₂, i₂, h'₂), env₂) := by
                  convert hset3 using 1
                  simp only [TC.Lens.pair, TC.Regs.cfg_get_ref, TC.Regs.cfg_get_slotIn,
                    refDataLens_get, Function.update_self, Option.bind_some, inField_get_slotLab,
                    LC.Lab1.inLens, Option.isSome_some, and_self, if_true, TC.Regs.cfg_set_ref,
                    TC.Regs.cfg_set_slotIn, refDataLens_set, Option.map_some, Function.update_idem,
                    ← hw2]
                  congr 1; congr 1
                  cases ht : P.pattern t <;>
                    simp [slotLab, ht, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
                have h1 := Prod.mk.inj hset3'
                have h2 := Prod.mk.inj h1.1
                have h3 := Prod.mk.inj h2.1
                have h4 := Prod.mk.inj h1.2
                have h5 := Prod.mk.inj h4.1
                have h6 := Prod.mk.inj h5.2
                exact ⟨rfl, rfl, rfl, h3.2, h2.2, h5.1, h6.2, y, by rw [← h4.2, h3.1]⟩
              · dsimp only
                rw [if_neg (by rintro ⟨h1, _⟩; exact hi1 h1)]
          · dsimp only
            rw [if_neg hu1]
        · dsimp only
          rw [if_neg ha1]
    · rw [if_pos hC₁, if_neg hP₁, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun z _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun h' _ =>
        Finset.sum_eq_zero fun env' _ => ?_
      split_ifs with h1 _
      · exfalso
        obtain ⟨u, hu⟩ := h1.2.2.2.2.2
        have ht1 : env₁ t = some (slotLab P t (.tagP i₁ u)) := by rw [hu, Function.update_self]
        exact hP₁ ((isSlotTagP_eq_true_iff P t _).mpr ⟨i₁, u, ht1⟩)
      · simp
      · simp
      · simp
  · rw [if_neg hC₁, zero_mul]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun z _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun env' _ => ?_
    split_ifs with h1 _
    · exfalso
      obtain ⟨u, hu⟩ := h1.2.2.2.2.2
      have hs1 : env₁ s = some (slotLab P s (.tagC u a₁)) := by
        rw [hu, Function.update_of_ne hst, Function.update_self]
      exact hC₁ ((isSlotTagC_eq_true_iff P s _).mpr ⟨u, a₁, hs1⟩)
    · simp
    · simp
    · simp

/-- Squared norm of `Γ_{st} v` (`s ≠ t`) as the expectation of the three Bell projectors on the
tagged sector (`[L20]` unweighted form). -/
theorem normSq_Γ_mulVec {s t : Fin P.L} (hst : s ≠ t) (v : PsiCfg P k κ → ℂ) :
    ∑ ω' : RestCfg P k κ, ‖(Γ P k κ s t *ᵥ v) ω'‖ ^ 2 =
      (star v ⬝ᵥ ((tagCProj P k κ s * tagPProj P k κ t *
        (psiRegs P k κ).bellAt .out (Oreg s) *
        (psiRegs P k κ).bellAt (Ireg s) (Oreg t) *
        (psiRegs P k κ).bellAt .ref (Ireg t)) *ᵥ v)).re := by
  have h1 : star (Γ P k κ s t *ᵥ v) ⬝ᵥ (Γ P k κ s t *ᵥ v) =
      star v ⬝ᵥ (((Γ P k κ s t)ᴴ * Γ P k κ s t) *ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  rw [LC.LCPurifiedAux.star_dotProduct_self, Γ_conjTranspose_mul_Γ P hst] at h1
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h1)

/-- **Plan `move_E_across_bell`** (`[L11]`(2), `weights.tex` `app:lost`): moving a middle filter
`E` from `O_t` across the Bell bra `⟨Φ|_{I_s, O_t}` to `I_s` transposes it.  Holds for all `s, t`. -/
theorem move_E_across_bell (s t : Fin P.L) (E : CMatrix (TC.Dat k)) :
    Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E =
      Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) Eᵀ := by
  by_cases hst : s = t
  · subst hst; simp
  ext ω' ω
  obtain ⟨⟨h, z⟩, ⟨c, h'⟩, env'⟩ := ω'
  obtain ⟨⟨⟨a, h₁⟩, z₁⟩, ⟨c₁, i, h'₁⟩, env⟩ := ω
  have hL_none : ∀ (hO : ((psiRegs P k κ).lens (Oreg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = none),
      (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := fun hO =>
    rect_mul_op_apply_of_get_eq_none hO E (Γ P k κ s t) _
  have hR_none : ∀ (hI : ((psiRegs P k κ).lens (Ireg s)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = none),
      (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) Eᵀ) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := fun hI =>
    rect_mul_op_apply_of_get_eq_none hI Eᵀ (Γ P k κ s t) _
  cases hC : isSlotTagC P s (env s)
  · have hL0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
      cases hO : ((psiRegs P k κ).lens (Oreg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) with
      | none => exact hL_none hO
      | some u₂ =>
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Oreg t)) hO]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Γ_apply_eq, if_neg, zero_mul]
        rintro ⟨_, _, _, hs', ht', u, henv⟩
        have hs_eq : env s = some (slotLab P s (.tagC u a)) := by
          have := congrFun henv s
          simp only [psiRegs, TC.Regs.cfg_set_slotOut, Function.update_of_ne hst,
            Function.update_self] at this
          exact this
        have := (isSlotTagC_eq_true_iff P s _).mpr ⟨u, a, hs_eq⟩
        rw [hC] at this; cases this
    have hR0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) Eᵀ) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
      cases hI : ((psiRegs P k κ).lens (Ireg s)).get (((a, h₁), z₁), (c₁, i, h'₁), env) with
      | none => exact hR_none hI
      | some u₁ =>
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hI]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Γ_apply_eq, if_neg, zero_mul]
        rintro ⟨_, _, _, hs', ht', u, henv⟩
        have hs_eq : ((psiRegs P k κ).lens (Ireg s)).set (((a, h₁), z₁), (c₁, i, h'₁), env) x |>.2.2 s =
            some (slotLab P s (.tagC u a)) := by
          have := congrFun henv s
          rw [Function.update_of_ne hst, Function.update_self] at this
          simpa [psiRegs, TC.Regs.cfg_set_slotIn] using this
        have hC' : isSlotTagC P s (((psiRegs P k κ).lens (Ireg s)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x |>.2.2 s) = true :=
          (isSlotTagC_eq_true_iff P s _).mpr ⟨u, a, hs_eq⟩
        have hpres : isSlotTagC P s ((((psiRegs P k κ).lens (Ireg s)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 s) = isSlotTagC P s (env s) := by
          simp only [psiRegs, TC.Regs.cfg_set_slotIn, Function.update_self]
          cases hs : env s with
          | none => rfl
          | some val =>
            cases val with
            | inl l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
            | inr l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
        rw [hpres, hC] at hC'; cases hC'
    rw [hL0, hR0]
  · obtain ⟨u₁, a₀, hsu⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
    have hI : ((psiRegs P k κ).lens (Ireg s)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some u₁ := by
      simp [psiRegs, hsu, inField_get_slotLab, LC.Lab1.inLens]
    cases hP : isSlotTagP P t (env t)
    · have hL0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg t) E) ((h, z), (c, h'), env')
          (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
        cases hO : ((psiRegs P k κ).lens (Oreg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) with
        | none => exact hL_none hO
        | some u₂ =>
          rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Oreg t)) hO]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Γ_apply_eq, if_neg, zero_mul]
          rintro ⟨_, _, _, _, _, u, henv⟩
          have ht_eq := congrFun henv t
          rw [Function.update_self] at ht_eq
          have hP' : isSlotTagP P t ((((psiRegs P k κ).lens (Oreg t)).set
              (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 t) = true :=
            (isSlotTagP_eq_true_iff P t _).mpr ⟨i, u, ht_eq⟩
          have hpres : isSlotTagP P t ((((psiRegs P k κ).lens (Oreg t)).set
              (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 t) = isSlotTagP P t (env t) := by
            simp only [psiRegs, TC.Regs.cfg_set_slotOut, Function.update_self]
            cases ht : env t with
            | none => rfl
            | some val =>
              cases val with
              | inl l => cases l <;> cases hp : P.pattern t <;>
                  simp [isSlotTagP, isTagPLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
              | inr l => cases l <;> cases hp : P.pattern t <;>
                  simp [isSlotTagP, isTagPLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
          rw [hpres, hP] at hP'; cases hP'
      have hR0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg s) Eᵀ) ((h, z), (c, h'), env')
          (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hI]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Γ_apply_eq, if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, u, henv⟩
        have ht_eq := congrFun henv t
        simp only [psiRegs, TC.Regs.cfg_set_slotIn, Function.update_of_ne (Ne.symm hst),
          Function.update_self] at ht_eq
        have := (isSlotTagP_eq_true_iff P t _).mpr ⟨i, u, ht_eq⟩
        rw [hP] at this; cases this
      rw [hL0, hR0]
    · obtain ⟨i₀, u₂, htu⟩ := (isSlotTagP_eq_true_iff P t _).mp hP
      have hO : ((psiRegs P k κ).lens (Oreg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some u₂ := by
        simp [psiRegs, htu, outField_get_slotLab, LC.Lab1.outLens]
      have hsetO : ∀ x : TC.Dat k,
          ((psiRegs P k κ).lens (Oreg t)).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
            (((a, h₁), z₁), (c₁, i, h'₁),
              Function.update env t (some (slotLab P t (.tagP i₀ x)))) := by
        intro x
        simp only [psiRegs, TC.Regs.cfg_set_slotOut, htu, Option.map_some]
        congr 1; congr 1; congr 1; congr 1
        cases ht : P.pattern t <;>
          simp [slotLab, ht, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
      have hsetI : ∀ x : TC.Dat k,
          ((psiRegs P k κ).lens (Ireg s)).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
            (((a, h₁), z₁), (c₁, i, h'₁),
              Function.update env s (some (slotLab P s (.tagC x a₀)))) := by
        intro x
        simp only [psiRegs, TC.Regs.cfg_set_slotIn, hsu, Option.map_some]
        congr 1; congr 1; congr 1; congr 1
        cases hs : P.pattern s <;>
          simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
      rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Oreg t)) hO,
        TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hI]
      simp_rw [hsetO, hsetI, Γ_apply_eq]
      by_cases hbase : h = h₁ ∧ z = z₁ ∧ c = c₁ ∧ h' = h'₁ ∧ env' s = none ∧ env' t = none ∧
          a₀ = a ∧ i₀ = i ∧ Function.update (Function.update env s none) t none = env'
      · obtain ⟨rfl, rfl, rfl, rfl, hs', ht', rfl, rfl, hupd⟩ := hbase
        rw [Finset.sum_eq_single u₁]
        · rw [Finset.sum_eq_single u₂]
          · have hL_env : Function.update env t (some (slotLab P t (.tagP i₀ u₁))) =
                Function.update (Function.update env' s (some (slotLab P s (.tagC u₁ a₀))))
                  t (some (slotLab P t (.tagP i₀ u₁))) :=
              (env_eq_update2_iff hst hs' ht').mp
                ⟨by
                  rw [← hupd]
                  funext j
                  by_cases hjt : j = t
                  · subst hjt; simp
                  · by_cases hjs : j = s
                    · subst hjs; simp [Function.update_of_ne hst]
                    · simp [Function.update_of_ne hjt, Function.update_of_ne hjs],
                  by rw [Function.update_of_ne hst, hsu], Function.update_self _ _ _⟩
            have hR_env : Function.update env s (some (slotLab P s (.tagC u₂ a₀))) =
                Function.update (Function.update env' s (some (slotLab P s (.tagC u₂ a₀))))
                  t (some (slotLab P t (.tagP i₀ u₂))) :=
              (env_eq_update2_iff hst hs' ht').mp
                ⟨by rw [← hupd, Function.update_idem], Function.update_self _ _ _,
                  by rw [Function.update_of_ne (Ne.symm hst), htu]⟩
            rw [if_pos ⟨hst, rfl, rfl, hs', ht', u₁, hL_env⟩,
              if_pos ⟨hst, rfl, rfl, hs', ht', u₂, hR_env⟩, Matrix.transpose_apply]
          · intro x _ hx
            rw [if_neg, zero_mul]
            rintro ⟨_, _, _, _, _, u, henv⟩
            have h1 := congrFun henv s
            rw [Function.update_self, Function.update_of_ne hst, Function.update_self] at h1
            have h2 := congrFun henv t
            rw [Function.update_of_ne (Ne.symm hst), htu, Function.update_self] at h2
            have hu1 : x = u := by injection slotLab_injective P s (Option.some.inj h1)
            have hu2 : u₂ = u := by injection slotLab_injective P t (Option.some.inj h2)
            exact hx (hu1.trans hu2.symm)
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro x _ hx
          rw [if_neg, zero_mul]
          rintro ⟨_, _, _, _, _, u, henv⟩
          have h1 := congrFun henv s
          rw [Function.update_of_ne hst, hsu, Function.update_of_ne hst, Function.update_self] at h1
          have h2 := congrFun henv t
          rw [Function.update_self, Function.update_self] at h2
          have hu1 : u₁ = u := by injection slotLab_injective P s (Option.some.inj h1)
          have hu2 : x = u := by injection slotLab_injective P t (Option.some.inj h2)
          exact hx (hu2.trans hu1.symm)
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · have hL0 : ∑ x : TC.Dat k,
            (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, Function.update env t (some (slotLab P t (.tagP i₀ x))) =
                  Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                    t (some (slotLab P t (.tagP i u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * E x u₂ = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg, zero_mul]
          rintro ⟨_, h1, h2, hs', ht', u, henv⟩
          obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
          rw [Function.update_of_ne hst, hsu] at hse
          rw [Function.update_self] at hte
          have ha : a₀ = a := by injection slotLab_injective P s (Option.some.inj hse)
          have hi : i₀ = i := by injection slotLab_injective P t (Option.some.inj hte)
          rw [show Function.update (Function.update (Function.update env t (some (slotLab P t (.tagP i₀ x)))) s none) t none =
              Function.update (Function.update env s none) t none by
            funext j
            by_cases hjt : j = t
            · subst hjt; simp
            · by_cases hjs : j = s
              · subst hjs; simp [Function.update_of_ne hst]
              · simp [Function.update_of_ne hjt, Function.update_of_ne hjs]] at hupd
          exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
            congrArg Prod.snd h2, hs', ht', ha, hi, hupd⟩
        have hR0 : ∑ x : TC.Dat k,
            (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
                ∃ u : TC.Dat k, Function.update env s (some (slotLab P s (.tagC x a₀))) =
                  Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                    t (some (slotLab P t (.tagP i u))) then
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * Eᵀ x u₁ = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg, zero_mul]
          rintro ⟨_, h1, h2, hs', ht', u, henv⟩
          obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
          rw [Function.update_self] at hse
          rw [Function.update_of_ne (Ne.symm hst), htu] at hte
          have ha : a₀ = a := by injection slotLab_injective P s (Option.some.inj hse)
          have hi : i₀ = i := by injection slotLab_injective P t (Option.some.inj hte)
          rw [Function.update_idem] at hupd
          exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
            congrArg Prod.snd h2, hs', ht', ha, hi, hupd⟩
        rw [hL0, hR0]

/-- Moving a filter `A` from `F` across `⟨Φ|_{F, O_s}` to `O_s` transposes it. -/
theorem move_F_across_bell (s t : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Γ P k κ s t * (psiRegs P k κ).op1 .out A =
      Γ P k κ s t * (psiRegs P k κ).op1 (Oreg s) Aᵀ := by
  by_cases hst : s = t
  · subst hst; simp
  ext ω' ω
  obtain ⟨⟨h, z⟩, ⟨c, h'⟩, env'⟩ := ω'
  obtain ⟨⟨⟨a, h₁⟩, z₁⟩, ⟨c₁, i, h'₁⟩, env⟩ := ω
  have hF : ((psiRegs P k κ).lens .out).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some a := rfl
  have hsetF : ∀ x : TC.Dat k,
      ((psiRegs P k κ).lens .out).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
        (((x, h₁), z₁), (c₁, i, h'₁), env) := fun _ => rfl
  rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful .out) hF]
  simp_rw [hsetF]
  cases hC : isSlotTagC P s (env s)
  · have hL0 : ∑ x : TC.Dat k,
        Γ P k κ s t ((h, z), (c, h'), env')
          (((psiRegs P k κ).lens .out).set (((a, h₁), z₁), (c₁, i, h'₁), env) x) * A x a = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Γ_apply_eq, if_neg, zero_mul]
      rintro ⟨_, _, _, _, _, u, henv⟩
      have hs_eq : env s = some (slotLab P s (.tagC u x)) := by
        simpa [psiRegs, Function.update_of_ne hst] using congrFun henv s
      have := (isSlotTagC_eq_true_iff P s _).mpr ⟨u, x, hs_eq⟩
      rw [hC] at this; cases this
    have hR0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Oreg s) Aᵀ) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
      cases hO : ((psiRegs P k κ).lens (Oreg s)).get (((a, h₁), z₁), (c₁, i, h'₁), env) with
      | none => exact rect_mul_op_apply_of_get_eq_none hO Aᵀ (Γ P k κ s t) _
      | some a₀ =>
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Oreg s)) hO]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Γ_apply_eq, if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, u, henv⟩
        have hs_eq := congrFun henv s
        rw [Function.update_of_ne hst, Function.update_self] at hs_eq
        have hC' : isSlotTagC P s ((((psiRegs P k κ).lens (Oreg s)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 s) = true :=
          (isSlotTagC_eq_true_iff P s _).mpr ⟨u, a, hs_eq⟩
        have hpres : isSlotTagC P s ((((psiRegs P k κ).lens (Oreg s)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 s) = isSlotTagC P s (env s) := by
          simp only [psiRegs, TC.Regs.cfg_set_slotOut, Function.update_self]
          cases hs : env s with
          | none => rfl
          | some val =>
            cases val with
            | inl l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
            | inr l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
        rw [hpres, hC] at hC'; cases hC'
    simp_rw [hsetF] at hL0
    rw [hL0, hR0]
  · obtain ⟨u₀, a₀, hsu⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
    have hO : ((psiRegs P k κ).lens (Oreg s)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some a₀ := by
      simp [psiRegs, hsu, outField_get_slotLab, LC.Lab1.outLens]
    have hsetO : ∀ x : TC.Dat k,
        ((psiRegs P k κ).lens (Oreg s)).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
          (((a, h₁), z₁), (c₁, i, h'₁),
            Function.update env s (some (slotLab P s (.tagC u₀ x)))) := by
      intro x
      simp only [psiRegs, TC.Regs.cfg_set_slotOut, hsu, Option.map_some]
      congr 1; congr 1; congr 1; congr 1
      cases hs : P.pattern s <;>
        simp [slotLab, hs, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Oreg s)) hO]
    simp_rw [hsetO, Γ_apply_eq]
    by_cases hbase : h = h₁ ∧ z = z₁ ∧ c = c₁ ∧ h' = h'₁ ∧ env' s = none ∧ env' t = none ∧
        env t = some (slotLab P t (.tagP i u₀)) ∧
        Function.update (Function.update env s none) t none = env'
    · obtain ⟨rfl, rfl, rfl, rfl, hs', ht', htu, hupd⟩ := hbase
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single a]
        · have hL_env : env = Function.update (Function.update env' s (some (slotLab P s (.tagC u₀ a₀))))
              t (some (slotLab P t (.tagP i u₀))) :=
            (env_eq_update2_iff hst hs' ht').mp ⟨hupd, hsu, htu⟩
          have hR_env : Function.update env s (some (slotLab P s (.tagC u₀ a))) =
              Function.update (Function.update env' s (some (slotLab P s (.tagC u₀ a))))
                t (some (slotLab P t (.tagP i u₀))) :=
            (env_eq_update2_iff hst hs' ht').mp
              ⟨by rw [← hupd, Function.update_idem], Function.update_self _ _ _,
                by rw [Function.update_of_ne (Ne.symm hst), htu]⟩
          rw [if_pos ⟨hst, rfl, rfl, hs', ht', u₀, hL_env⟩,
            if_pos ⟨hst, rfl, rfl, hs', ht', u₀, hR_env⟩, Matrix.transpose_apply]
        · intro x _ hx
          rw [if_neg, zero_mul]
          rintro ⟨_, _, _, _, _, u, henv⟩
          have h1 := congrFun henv s
          rw [Function.update_self, Function.update_of_ne hst, Function.update_self] at h1
          have := slotLab_injective P s (Option.some.inj h1)
          exact hx (by injection this)
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx
        rw [if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, u, henv⟩
        have h1 := congrFun henv s
        simp only [hsu, Function.update_of_ne hst, Function.update_self] at h1
        have := slotLab_injective P s (Option.some.inj h1)
        exact hx (Eq.symm (by injection this))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hL0 : ∑ x : TC.Dat k,
          (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
              ∃ u : TC.Dat k, env = Function.update (Function.update env' s (some (slotLab P s (.tagC u x))))
                t (some (slotLab P t (.tagP i u))) then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * A x a = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg, zero_mul]
        rintro ⟨_, h1, h2, hs', ht', u, henv⟩
        obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
        have hu : u = u₀ := by injection slotLab_injective P s (Option.some.inj (hse.symm.trans hsu))
        subst hu
        exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
          congrArg Prod.snd h2, hs', ht', hte, hupd⟩
      have hR0 : ∑ x : TC.Dat k,
          (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
              ∃ u : TC.Dat k, Function.update env s (some (slotLab P s (.tagC u₀ x))) =
                Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i u))) then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * Aᵀ x a₀ = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg, zero_mul]
        rintro ⟨_, h1, h2, hs', ht', u, henv⟩
        obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
        rw [Function.update_self] at hse
        rw [Function.update_of_ne (Ne.symm hst)] at hte
        have hu : u₀ = u := by injection slotLab_injective P s (Option.some.inj hse)
        subst hu
        rw [Function.update_idem] at hupd
        exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
          congrArg Prod.snd h2, hs', ht', hte, hupd⟩
      rw [hL0, hR0]

/-- Moving a filter `M` from `R` across `⟨Φ|_{R, I_t}` to `I_t` transposes it. -/
theorem move_R_across_bell (s t : Fin P.L) (M : CMatrix (TC.Dat k)) :
    Γ P k κ s t * (psiRegs P k κ).op1 .ref M =
      Γ P k κ s t * (psiRegs P k κ).op1 (Ireg t) Mᵀ := by
  by_cases hst : s = t
  · subst hst; simp
  ext ω' ω
  obtain ⟨⟨h, z⟩, ⟨c, h'⟩, env'⟩ := ω'
  obtain ⟨⟨⟨a, h₁⟩, z₁⟩, ⟨c₁, i, h'₁⟩, env⟩ := ω
  have hR : ((psiRegs P k κ).lens .ref).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some i := rfl
  have hsetR : ∀ x : TC.Dat k,
      ((psiRegs P k κ).lens .ref).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
        (((a, h₁), z₁), (c₁, x, h'₁), env) := fun _ => rfl
  rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful .ref) hR]
  simp_rw [hsetR]
  cases hP : isSlotTagP P t (env t)
  · have hL0 : ∑ x : TC.Dat k,
        Γ P k κ s t ((h, z), (c, h'), env')
          (((psiRegs P k κ).lens .ref).set (((a, h₁), z₁), (c₁, i, h'₁), env) x) * M x i = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Γ_apply_eq, if_neg, zero_mul]
      rintro ⟨_, _, _, _, _, u, henv⟩
      have ht_eq : env t = some (slotLab P t (.tagP x u)) := by
        simpa [psiRegs] using congrFun henv t
      have := (isSlotTagP_eq_true_iff P t _).mpr ⟨x, u, ht_eq⟩
      rw [hP] at this; cases this
    have hR0 : (Γ P k κ s t * (psiRegs P k κ).op1 (Ireg t) Mᵀ) ((h, z), (c, h'), env')
        (((a, h₁), z₁), (c₁, i, h'₁), env) = 0 := by
      cases hI : ((psiRegs P k κ).lens (Ireg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) with
      | none => exact rect_mul_op_apply_of_get_eq_none hI Mᵀ (Γ P k κ s t) _
      | some i₀ =>
        rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg t)) hI]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Γ_apply_eq, if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, u, henv⟩
        have ht_eq := congrFun henv t
        rw [Function.update_self] at ht_eq
        have hP' : isSlotTagP P t ((((psiRegs P k κ).lens (Ireg t)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 t) = true :=
          (isSlotTagP_eq_true_iff P t _).mpr ⟨i, u, ht_eq⟩
        have hpres : isSlotTagP P t ((((psiRegs P k κ).lens (Ireg t)).set
            (((a, h₁), z₁), (c₁, i, h'₁), env) x).2.2 t) = isSlotTagP P t (env t) := by
          simp only [psiRegs, TC.Regs.cfg_set_slotIn, Function.update_self]
          cases ht : env t with
          | none => rfl
          | some val =>
            cases val with
            | inl l => cases l <;> cases hp : P.pattern t <;>
                simp [isSlotTagP, isTagPLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
            | inr l => cases l <;> cases hp : P.pattern t <;>
                simp [isSlotTagP, isTagPLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
        rw [hpres, hP] at hP'; cases hP'
    simp_rw [hsetR] at hL0
    rw [hL0, hR0]
  · obtain ⟨i₀, u₀, htu⟩ := (isSlotTagP_eq_true_iff P t _).mp hP
    have hI : ((psiRegs P k κ).lens (Ireg t)).get (((a, h₁), z₁), (c₁, i, h'₁), env) = some i₀ := by
      simp [psiRegs, htu, inField_get_slotLab, LC.Lab1.inLens]
    have hsetI : ∀ x : TC.Dat k,
        ((psiRegs P k κ).lens (Ireg t)).set (((a, h₁), z₁), (c₁, i, h'₁), env) x =
          (((a, h₁), z₁), (c₁, i, h'₁),
            Function.update env t (some (slotLab P t (.tagP x u₀)))) := by
      intro x
      simp only [psiRegs, TC.Regs.cfg_set_slotIn, htu, Option.map_some]
      congr 1; congr 1; congr 1; congr 1
      cases ht : P.pattern t <;>
        simp [slotLab, ht, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg t)) hI]
    simp_rw [hsetI, Γ_apply_eq]
    by_cases hbase : h = h₁ ∧ z = z₁ ∧ c = c₁ ∧ h' = h'₁ ∧ env' s = none ∧ env' t = none ∧
        env s = some (slotLab P s (.tagC u₀ a)) ∧
        Function.update (Function.update env s none) t none = env'
    · obtain ⟨rfl, rfl, rfl, rfl, hs', ht', hsu, hupd⟩ := hbase
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i]
        · have hL_env : env = Function.update (Function.update env' s (some (slotLab P s (.tagC u₀ a))))
              t (some (slotLab P t (.tagP i₀ u₀))) :=
            (env_eq_update2_iff hst hs' ht').mp ⟨hupd, hsu, htu⟩
          have hR_env : Function.update env t (some (slotLab P t (.tagP i u₀))) =
              Function.update (Function.update env' s (some (slotLab P s (.tagC u₀ a))))
                t (some (slotLab P t (.tagP i u₀))) :=
            (env_eq_update2_iff hst hs' ht').mp
              ⟨by
                rw [← hupd]
                funext j
                by_cases hjt : j = t
                · subst hjt; simp
                · by_cases hjs : j = s
                  · subst hjs; simp [Function.update_of_ne hst]
                  · simp [Function.update_of_ne hjt, Function.update_of_ne hjs],
                by rw [Function.update_of_ne hst, hsu], Function.update_self _ _ _⟩
          rw [if_pos ⟨hst, rfl, rfl, hs', ht', u₀, hL_env⟩,
            if_pos ⟨hst, rfl, rfl, hs', ht', u₀, hR_env⟩, Matrix.transpose_apply]
        · intro x _ hx
          rw [if_neg, zero_mul]
          rintro ⟨_, _, _, _, _, u, henv⟩
          have h1 := congrFun henv t
          rw [Function.update_self, Function.update_self] at h1
          have := slotLab_injective P t (Option.some.inj h1)
          exact hx (by injection this)
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx
        rw [if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, u, henv⟩
        have h1 := congrFun henv t
        rw [htu, Function.update_self] at h1
        have := slotLab_injective P t (Option.some.inj h1)
        exact hx (Eq.symm (by injection this))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hL0 : ∑ x : TC.Dat k,
          (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
              ∃ u : TC.Dat k, env = Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                t (some (slotLab P t (.tagP x u))) then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * M x i = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg, zero_mul]
        rintro ⟨_, h1, h2, hs', ht', u, henv⟩
        obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
        have hu : u = u₀ := by injection slotLab_injective P t (Option.some.inj (hte.symm.trans htu))
        subst hu
        exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
          congrArg Prod.snd h2, hs', ht', hse, hupd⟩
      have hR0 : ∑ x : TC.Dat k,
          (if s ≠ t ∧ (h, z) = (h₁, z₁) ∧ (c, h') = (c₁, h'₁) ∧ env' s = none ∧ env' t = none ∧
              ∃ u : TC.Dat k, Function.update env t (some (slotLab P t (.tagP x u₀))) =
                Function.update (Function.update env' s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i u))) then
            ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3 else 0) * Mᵀ x i₀ = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg, zero_mul]
        rintro ⟨_, h1, h2, hs', ht', u, henv⟩
        obtain ⟨hupd, hse, hte⟩ := (env_eq_update2_iff hst hs' ht').mpr henv
        rw [Function.update_of_ne hst] at hse
        rw [Function.update_self] at hte
        have hu : u₀ = u := by injection slotLab_injective P t (Option.some.inj hte)
        subst hu
        rw [show Function.update (Function.update (Function.update env t (some (slotLab P t (.tagP x u₀)))) s none) t none =
            Function.update (Function.update env s none) t none by
          funext j
          by_cases hjt : j = t
          · subst hjt; simp
          · by_cases hjs : j = s
            · subst hjs; simp [Function.update_of_ne hst]
            · simp [Function.update_of_ne hjt, Function.update_of_ne hjs]] at hupd
        exact hbase ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
          congrArg Prod.snd h2, hs', ht', hse, hupd⟩
      rw [hL0, hR0]

/-- Pushing center filters `M_R` on `R` and `M_I` on `I_s` past `braFO s` onto `MidCfg` (`[L11]`,
`[L20]`). -/
theorem braFO_mul_op1_ref_slotIn (s : Fin P.L) (M_R M_I : CMatrix (TC.Dat k)) :
    braFO P k κ s * (psiRegs P k κ).op1 .ref M_R * (psiRegs P k κ).op1 (Ireg s) M_I =
      midCenterOp P k κ M_R M_I * braFO P k κ s := by
  ext ⟨⟨u, h, z⟩, ⟨c, i, h'⟩, env'⟩ ⟨⟨⟨a, h₁⟩, z₁⟩, ⟨c₁, i₁, h'₁⟩, env⟩
  have hR_op : ∀ (ω : PsiCfg P k κ),
      (braFO P k κ s * (psiRegs P k κ).op1 .ref M_R) ((u, h, z), (c, i, h'), env') ω =
        if (h, z) = (ω.1.1.2, ω.1.2) ∧ c = ω.2.1.1 ∧ h' = ω.2.1.2.2 ∧
            env' s = none ∧ Function.update ω.2.2 s none = env' ∧
            ω.2.2 s = some (slotLab P s (.tagC u ω.1.1.1)) then
          (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * M_R i ω.2.1.2.1
        else 0 := by
    intro ⟨⟨⟨a', h₂⟩, z₂⟩, ⟨c₂, i₂, h'₂⟩, env₂⟩
    rw [TC.Regs.op1, rect_mul_op_apply_of_get ((psiRegs P k κ).lawful .ref) rfl]
    simp only [braFO, Matrix.of_apply, psiRegs, TC.Regs.cfg_set_ref, refDataLens_set]
    by_cases hcond : (h, z) = (h₂, z₂) ∧ c = c₂ ∧ h' = h'₂ ∧
        env' s = none ∧ Function.update env₂ s none = env' ∧
        env₂ s = some (slotLab P s (.tagC u a'))
    · obtain ⟨h1, rfl, rfl, hs', hupd, hse⟩ := hcond
      rw [if_pos ⟨h1, rfl, rfl, hs', hupd, hse⟩, Finset.sum_eq_single i]
      · rw [if_pos ⟨h1, rfl, hs', hupd, hse⟩]
      · intro x _ hx; rw [if_neg (by rintro ⟨_, href, _⟩; exact hx (congrArg (fun r => r.2.1) href).symm), zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg, zero_mul]
      rintro ⟨h1, href, hs', hupd, hse⟩
      exact hcond ⟨h1, congrArg Prod.fst href, congrArg (fun r => r.2.2) href, hs', hupd, hse⟩
  cases hC : isSlotTagC P s (env s)
  · have hL0 : ((braFO P k κ s * (psiRegs P k κ).op1 .ref M_R) * (psiRegs P k κ).op1 (Ireg s) M_I)
        ((u, h, z), (c, i, h'), env') (((a, h₁), z₁), (c₁, i₁, h'₁), env) = 0 := by
      cases hI : ((psiRegs P k κ).lens (Ireg s)).get (((a, h₁), z₁), (c₁, i₁, h'₁), env) with
      | none => exact rect_mul_op_apply_of_get_eq_none hI M_I _ _
      | some u₀ =>
        rw [show (psiRegs P k κ).op1 (Ireg s) M_I = ((psiRegs P k κ).lens (Ireg s)).op M_I from rfl,
          rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hI]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hR_op, if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, hse⟩
        have hC' : isSlotTagC P s ((((psiRegs P k κ).lens (Ireg s)).set
            (((a, h₁), z₁), (c₁, i₁, h'₁), env) x).2.2 s) = true :=
          (isSlotTagC_eq_true_iff P s _).mpr ⟨u, a, hse⟩
        have hpres : isSlotTagC P s ((((psiRegs P k κ).lens (Ireg s)).set
            (((a, h₁), z₁), (c₁, i₁, h'₁), env) x).2.2 s) = isSlotTagC P s (env s) := by
          simp only [psiRegs, TC.Regs.cfg_set_slotIn, Function.update_self]
          cases hs : env s with
          | none => rfl
          | some val =>
            cases val with
            | inl l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
            | inr l => cases l <;> cases hp : P.pattern s <;>
                simp [isSlotTagC, isTagCLab, hp, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
        rw [hpres, hC] at hC'; cases hC'
    have hR0 : (midCenterOp P k κ M_R M_I * braFO P k κ s)
        ((u, h, z), (c, i, h'), env') (((a, h₁), z₁), (c₁, i₁, h'₁), env) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ω'' _ => ?_
      simp only [braFO, Matrix.of_apply]
      split_ifs with h2
      · exact absurd ((isSlotTagC_eq_true_iff P s _).mpr ⟨ω''.1.1, a, h2.2.2.2.2⟩) (by simp [hC])
      · simp
    rw [hL0, hR0]
  · obtain ⟨u₀, a₀, hsu⟩ := (isSlotTagC_eq_true_iff P s _).mp hC
    have hI : ((psiRegs P k κ).lens (Ireg s)).get (((a, h₁), z₁), (c₁, i₁, h'₁), env) = some u₀ := by
      simp [psiRegs, hsu, inField_get_slotLab, LC.Lab1.inLens]
    have hsetI : ∀ x : TC.Dat k,
        ((psiRegs P k κ).lens (Ireg s)).set (((a, h₁), z₁), (c₁, i₁, h'₁), env) x =
          (((a, h₁), z₁), (c₁, i₁, h'₁),
            Function.update env s (some (slotLab P s (.tagC x a₀)))) := by
      intro x
      simp only [psiRegs, TC.Regs.cfg_set_slotIn, hsu, Option.map_some]
      congr 1; congr 1; congr 1; congr 1
      cases hs : P.pattern s <;>
        simp [slotLab, hs, TC.HasData.inField, TC.Lens.sum, LC.Lab1.inLens]
    rw [show (psiRegs P k κ).op1 (Ireg s) M_I = ((psiRegs P k κ).lens (Ireg s)).op M_I from rfl,
      rect_mul_op_apply_of_get ((psiRegs P k κ).lawful (Ireg s)) hI,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hsetI, hR_op]
    by_cases hbase : (h, z) = (h₁, z₁) ∧ c = c₁ ∧ h' = h'₁ ∧ env' s = none ∧
        Function.update env s none = env' ∧ a₀ = a
    · obtain ⟨h1, rfl, rfl, hs', hupd, rfl⟩ := hbase
      rw [Finset.sum_eq_single u]
      · rw [if_pos ⟨h1, rfl, rfl, hs', by rw [Function.update_idem, hupd], Function.update_self _ _ _⟩]
        simp only [midCenterOp, braFO, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single h]
          · rw [Finset.sum_eq_single z]
            · rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single i₁]
                · rw [Finset.sum_eq_single h']
                  · rw [Finset.sum_eq_single env']
                    · rw [if_pos ⟨h1.symm ▸ rfl, rfl, rfl, rfl⟩,
                        if_pos ⟨h1, rfl, hs', hupd, hsu⟩]
                      ring
                    · intro env'' _ henv''; simp [henv''.symm]
                    · intro h0; exact absurd (Finset.mem_univ _) h0
                  · intro h'' _ hh''; simp [hh''.symm]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro i₂ _ hi₂
                  refine Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env'' _ => ?_
                  split_ifs with ha hb
                  · exact absurd (congrArg (fun r => r.2.1) hb.2.1) hi₂
                  · simp
                  · simp
                  · simp
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro c₂ _ hc₂
                refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun h'' _ =>
                  Finset.sum_eq_zero fun env'' _ => ?_
                simp [hc₂.symm]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro z₂ _ hz₂
              refine Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun i₂ _ =>
                Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env'' _ => ?_
              simp [hz₂.symm]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro h₂ _ hh₂
            refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun c₂ _ =>
              Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun h'' _ =>
              Finset.sum_eq_zero fun env'' _ => ?_
            simp [hh₂.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro u₂ _ hu₂
          refine Finset.sum_eq_zero fun h₂ _ => Finset.sum_eq_zero fun z₂ _ =>
            Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun i₂ _ =>
            Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun env'' _ => ?_
          split_ifs with ha hb
          · have := slotLab_injective P s (Option.some.inj (hb.2.2.2.2.symm.trans hsu))
            exact absurd (by injection this) hu₂
          · simp
          · simp
          · simp
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx
        rw [if_neg, zero_mul]
        rintro ⟨_, _, _, _, _, hse⟩
        rw [Function.update_self] at hse
        have := slotLab_injective P s (Option.some.inj hse)
        exact hx (by injection this)
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hL0 : ∑ x : TC.Dat k,
          (if (h, z) = (h₁, z₁) ∧ c = c₁ ∧ h' = h'₁ ∧ env' s = none ∧
              Function.update (Function.update env s (some (slotLab P s (.tagC x a₀)))) s none = env' ∧
              Function.update env s (some (slotLab P s (.tagC x a₀))) s =
                some (slotLab P s (.tagC u a)) then
            (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * M_R i i₁ else 0) * M_I x u₀ = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg, zero_mul]
        rintro ⟨h1, h2, h3, hs', hupd, hse⟩
        rw [Function.update_idem] at hupd
        rw [Function.update_self] at hse
        have ha : a₀ = a := by injection slotLab_injective P s (Option.some.inj hse)
        exact hbase ⟨h1, h2, h3, hs', hupd, ha⟩
      have hR0 : ∑ ω₁' : TC.Dat k × Fin 2 × P.Junk, ∑ ω₂' : LC.Ref k × LowEnv P k κ,
          midCenterOp P k κ M_R M_I ((u, h, z), (c, i, h'), env') (ω₁', ω₂') *
            braFO P k κ s (ω₁', ω₂') (((a, h₁), z₁), (c₁, i₁, h'₁), env) = 0 := by
        refine Finset.sum_eq_zero fun ω₁' _ => Finset.sum_eq_zero fun ω₂' _ => ?_
        simp only [midCenterOp, braFO, Matrix.of_apply]
        split_ifs with ha hb
        · exfalso
          have h1 : (h, z) = (h₁, z₁) := ha.1.trans hb.1
          have h2 : c = c₁ := ha.2.1.trans (congrArg Prod.fst hb.2.1)
          have h3 : h' = h'₁ := ha.2.2.1.trans (congrArg (fun r => r.2.2) hb.2.1)
          have hs' : env' s = none := by rw [ha.2.2.2]; exact hb.2.2.1
          have hupd : Function.update env s none = env' := by rw [hb.2.2.2.1, ← ha.2.2.2]
          have ha' : a₀ = a := by
            injection slotLab_injective P s (Option.some.inj (hsu.symm.trans hb.2.2.2.2))
          exact hbase ⟨h1, h2, h3, hs', hupd, ha'⟩
        · simp
        · simp
        · simp
      rw [hL0, hR0]

/-- Explicit index expansion of `⟨Γ_{ts} x, Γ_{st} y⟩` for `s ≠ t` (used by `LAppSequences` for
the shortest sequence `[L5]` / `eq:shortest`). -/
theorem inner_Γ_swap {s t : Fin P.L} (hst : s ≠ t) (x y : PsiCfg P k κ → ℂ) :
    star (Γ P k κ t s *ᵥ x) ⬝ᵥ (Γ P k κ s t *ᵥ y) =
      ((2 ^ k : ℂ)⁻¹) ^ 3 *
        ∑ h : Fin 2, ∑ z : P.Junk, ∑ c : Fin 2, ∑ h' : Fin 2, ∑ env : LowEnv P k κ,
          if env s = none ∧ env t = none then
            (∑ g : TC.Dat k, ∑ v : TC.Dat k, ∑ l : TC.Dat k,
              star (x (((g, h), z), (c, l, h'),
                Function.update (Function.update env t (some (slotLab P t (.tagC v g))))
                  s (some (slotLab P s (.tagP l v)))))) *
            (∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ i : TC.Dat k,
              y (((a, h), z), (c, i, h'),
                Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i u)))))
          else 0 := by
  have hsq3 : star (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) *
      (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) = ((2 ^ k : ℂ)⁻¹) ^ 3 := by
    rw [star_pow, ← mul_pow, star_inv_sqrt_mul_low (pow_nonneg zero_le_two k),
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Γ_eq_bellBras, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h' _ =>
    Finset.sum_congr rfl fun env _ => ?_
  by_cases henv : env s = none ∧ env t = none
  · obtain ⟨hs, ht⟩ := henv
    rw [if_pos ⟨hst.symm, ht, hs⟩, if_pos ⟨hst, hs, ht⟩, if_pos ⟨hs, ht⟩]
    simp_rw [← Finset.mul_sum]
    rw [star_mul']
    calc star (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) *
            star (∑ g : TC.Dat k, ∑ v : TC.Dat k, ∑ l : TC.Dat k,
              x (((g, h), z), (c, l, h'),
                Function.update (Function.update env t (some (slotLab P t (.tagC v g))))
                  s (some (slotLab P s (.tagP l v))))) *
            ((((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) *
              ∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ i : TC.Dat k,
                y (((a, h), z), (c, i, h'),
                  Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                    t (some (slotLab P t (.tagP i u)))))
        = (star (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3) *
            (((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 3)) *
          ((∑ g : TC.Dat k, ∑ v : TC.Dat k, ∑ l : TC.Dat k,
              star (x (((g, h), z), (c, l, h'),
                Function.update (Function.update env t (some (slotLab P t (.tagC v g))))
                  s (some (slotLab P s (.tagP l v)))))) *
            (∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ i : TC.Dat k,
              y (((a, h), z), (c, i, h'),
                Function.update (Function.update env s (some (slotLab P s (.tagC u a))))
                  t (some (slotLab P t (.tagP i u)))))) := by
          simp only [star_sum]; ring
      _ = _ := by rw [hsq3]
  · rw [if_neg henv, mul_zero]
    have h1 : ¬(t ≠ s ∧ env t = none ∧ env s = none) := fun h => henv ⟨h.2.2, h.2.1⟩
    rw [if_neg h1, star_zero, zero_mul]

end Gamma

/-! ### Untouched fresh halves are maximally mixed (`fresh_halves_mixed`) -/

section FreshHalves

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The unnormalized reduced density matrix of the fresh half `O_s` at slot `s` on the tagged
sector (`isRet = false` for `P`-tagged outward calls, `isRet = true` for `C`-tagged returns),
tracing out the output, junk, reference, input half `I_s` and all other slots. -/
def freshReducedState (s : Fin P.L) (isRet : Bool) (v : LowOmegaOut P k κ → ℂ) :
    CMatrix (TC.Dat k) :=
  Matrix.of fun a b =>
    ∑ o : (Fin 2 × Fin D) × P.Junk, ∑ ref : LC.Ref k, ∑ env : LowEnv P k κ,
      if env s = none then
        ∑ u : TC.Dat k,
          v (o, ref, Function.update env s
              (some (slotLab P s (if isRet then .tagC u a else .tagP u a)))) *
            star (v (o, ref, Function.update env s
              (some (slotLab P s (if isRet then .tagC u b else .tagP u b)))))
      else 0

/-- Expectation of a test `E` on `O_s` (restricted to the tag `isRet` at slot `s`) equals
`Tr (E * freshReducedState P s isRet v)`. -/
theorem trace_mul_freshReducedState (s : Fin P.L) (isRet : Bool) (v : LowOmegaOut P k κ → ℂ)
    (E : CMatrix (TC.Dat k)) :
    (E * freshReducedState P s isRet v).trace =
      star v ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
        ((if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) *
          (refEnvRegs P.L k κ).op1 (Oreg s) E)) *ᵥ v) := by
  let tagE : TC.Dat k → TC.Dat k → LC.Lab1 k κ :=
    fun u a => if isRet then .tagC u a else .tagP u a
  let isT := fun (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) =>
    if isRet then isSlotTagC P s o else isSlotTagP P s o
  have hisT_iff : ∀ o, isT o = true ↔ ∃ u a : TC.Dat k, o = some (slotLab P s (tagE u a)) := by
    intro o; cases isRet <;> simp [isT, tagE, isSlotTagP_eq_true_iff, isSlotTagC_eq_true_iff]
  have htag_op : ∀ (o : (Fin 2 × Fin D) × P.Junk) (ref : LC.Ref k) (env : LowEnv P k κ),
      (((if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) *
          (refEnvRegs P.L k κ).op1 (Oreg s) E) *ᵥ fun q => v (o, q)) (ref, env) =
      if isT (env s) then
        match ((refEnvRegs P.L k κ).lens (Oreg s)).get (ref, env) with
        | some a => ∑ b : TC.Dat k, E a b * v (o, ((refEnvRegs P.L k κ).lens (Oreg s)).set (ref, env) b)
        | none => 0
      else 0 := by
    intro o ref env
    have hdiag : (if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) =
        Matrix.diagonal fun q => if isT (q.2 s) then (1 : ℂ) else 0 := by
      cases isRet <;> rfl
    rw [hdiag, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    split_ifs with hT
    · rw [one_mul]
      cases hg : ((refEnvRegs P.L k κ).lens (Oreg s)).get (ref, env) with
      | none =>
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, TC.Regs.op1] using
          TC.Lens.op_mul_apply_of_get_eq_none hg E (Matrix.of fun q _ => v (o, q)) (ref, env)
      | some a =>
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, TC.Regs.op1] using
          TC.Lens.op_mul_apply_of_get ((refEnvRegs P.L k κ).lawful (Oreg s)) hg E
            (Matrix.of fun q _ => v (o, q)) (ref, env)
    · rw [zero_mul]
  have hsum_env : ∀ (g : LowEnv P k κ → ℂ),
      (∀ env, isT (env s) = false → g env = 0) →
      ∑ env : LowEnv P k κ, g env =
        ∑ env : LowEnv P k κ, if env s = none then
          ∑ u : TC.Dat k, ∑ a : TC.Dat k, g (Function.update env s (some (slotLab P s (tagE u a))))
        else 0 := by
    intro g hg
    have hsplit : ∑ env : LowEnv P k κ, g env =
        ∑ p : {env : LowEnv P k κ // env s = none} × TC.Dat k × TC.Dat k,
          g (Function.update p.1.1 s (some (slotLab P s (tagE p.2.1 p.2.2)))) := by
      symm
      let φ : {env : LowEnv P k κ // env s = none} × TC.Dat k × TC.Dat k → LowEnv P k κ :=
        fun p => Function.update p.1.1 s (some (slotLab P s (tagE p.2.1 p.2.2)))
      have hinj : Function.Injective φ := by
        rintro ⟨⟨e₁, he₁⟩, u₁, a₁⟩ ⟨⟨e₂, he₂⟩, u₂, a₂⟩ h
        have hs := slotLab_injective P s (Option.some.inj (by simpa [φ] using congrFun h s))
        have hu : u₁ = u₂ := by cases isRet <;> simp only [tagE] at hs <;> injection hs
        have ha : a₁ = a₂ := by cases isRet <;> simp only [tagE] at hs <;> injection hs
        subst hu; subst ha
        have he : e₁ = e₂ := by
          funext j
          by_cases hj : j = s
          · subst hj; rw [he₁, he₂]
          · simpa [φ, Function.update_of_ne hj] using congrFun h j
        subst he; rfl
      exact (sum_eq_sum_of_injective φ hinj g fun env hnot => by
        cases hT : isT (env s)
        · exact hg env hT
        · exfalso
          obtain ⟨u, a, hua⟩ := (hisT_iff _).mp hT
          exact hnot (⟨Function.update env s none, Function.update_self _ _ _⟩, u, a) (by
            funext j
            by_cases hj : j = s
            · subst hj; simp [φ, hua]
            · simp [φ, Function.update_of_ne hj])).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hsub : ∑ p : {env : LowEnv P k κ // env s = none},
          ∑ q : TC.Dat k × TC.Dat k,
            g (Function.update p.1 s (some (slotLab P s (tagE q.1 q.2)))) =
        ∑ env : LowEnv P k κ, if env s = none then
          ∑ u : TC.Dat k, ∑ a : TC.Dat k, g (Function.update env s (some (slotLab P s (tagE u a))))
        else 0 := by
      refine (Finset.sum_subtype (Finset.univ.filter fun env : LowEnv P k κ => env s = none)
        (fun env => by simp)
        (fun env => ∑ q : TC.Dat k × TC.Dat k,
          g (Function.update env s (some (slotLab P s (tagE q.1 q.2)))))).symm.trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun env _ => ?_
      split_ifs with hs
      · exact Fintype.sum_prod_type _
      · rfl
    exact hsub
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k), one_kron_mulVec_apply]
  have hRHS_eq :
      ∑ o : (Fin 2 × Fin D) × P.Junk, ∑ ref : LC.Ref k, ∑ env : LowEnv P k κ,
        star (v (o, ref, env)) *
          ∑ q' : LC.Ref k × LowEnv P k κ,
            ((if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) *
              (refEnvRegs P.L k κ).op1 (Oreg s) E) (ref, env) q' * v (o, q') =
      ∑ o : (Fin 2 × Fin D) × P.Junk, ∑ ref : LC.Ref k, ∑ env : LowEnv P k κ,
        if env s = none then
          ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            E a b * (v (o, ref, Function.update env s (some (slotLab P s (tagE u b)))) *
              star (v (o, ref, Function.update env s (some (slotLab P s (tagE u a))))))
        else 0 := by
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ref _ => ?_
    rw [hsum_env _ fun env hT => by
      have hdiag : (if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) =
          Matrix.diagonal fun q => if isT (q.2 s) then (1 : ℂ) else 0 := by
        cases isRet <;> rfl
      have hz : ∑ q' : LC.Ref k × LowEnv P k κ,
          ((if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) *
            (refEnvRegs P.L k κ).op1 (Oreg s) E) (ref, env) q' * v (o, q') = 0 := by
        rw [hdiag]
        refine Finset.sum_eq_zero fun q' _ => ?_
        rw [Matrix.diagonal_mul, if_neg (by simp [hT]), zero_mul, zero_mul]
      rw [hz, mul_zero]]
    refine Finset.sum_congr rfl fun env _ => ?_
    by_cases hs : env s = none
    · rw [if_pos hs, if_pos hs]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
      have hT : isT (Function.update env s (some (slotLab P s (tagE u a))) s) = true :=
        (hisT_iff _).mpr ⟨u, a, Function.update_self _ _ _⟩
      have hO : ((refEnvRegs P.L k κ).lens (Oreg s)).get
          (ref, Function.update env s (some (slotLab P s (tagE u a)))) = some a := by
        change (Function.update env s (some (slotLab P s (tagE u a))) s).bind
          (TC.HasData.outField (k := k)).get = some a
        rw [Function.update_self, Option.bind_some, outField_get_slotLab]
        cases isRet <;> rfl
      have hsetO : ∀ b : TC.Dat k,
          ((refEnvRegs P.L k κ).lens (Oreg s)).set
            (ref, Function.update env s (some (slotLab P s (tagE u a)))) b =
          (ref, Function.update env s (some (slotLab P s (tagE u b)))) := by
        intro b
        change (ref, Function.update (Function.update env s (some (slotLab P s (tagE u a)))) s
          ((Function.update env s (some (slotLab P s (tagE u a))) s).map
            fun l => (TC.HasData.outField (k := k)).set l b)) = _
        rw [Function.update_self, Option.map_some, Function.update_idem]
        congr 1; congr 1; congr 1
        cases isRet <;> cases hp : P.pattern s <;>
          simp [tagE, slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
      have hmul_val : ∑ q' : LC.Ref k × LowEnv P k κ,
          ((if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s) *
            (refEnvRegs P.L k κ).op1 (Oreg s) E)
              (ref, Function.update env s (some (slotLab P s (tagE u a)))) q' * v (o, q') =
          ∑ b : TC.Dat k, E a b * v (o, ref, Function.update env s (some (slotLab P s (tagE u b)))) := by
        have h1 := htag_op o ref (Function.update env s (some (slotLab P s (tagE u a))))
        simp only [Matrix.mulVec, dotProduct, hT, if_true, hO, hsetO] at h1
        exact h1
      rw [hmul_val, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · rw [if_neg hs, if_neg hs]
  rw [hRHS_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, freshReducedState, Matrix.of_apply,
    Finset.mul_sum]
  calc ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ o : (Fin 2 × Fin D) × P.Junk, ∑ ref : LC.Ref k,
        ∑ env : LowEnv P k κ,
          E a b * (if env s = none then
            ∑ u : TC.Dat k, v (o, ref, Function.update env s (some (slotLab P s (tagE u b)))) *
              star (v (o, ref, Function.update env s (some (slotLab P s (tagE u a)))))
          else 0)
      = ∑ o : (Fin 2 × Fin D) × P.Junk, ∑ ref : LC.Ref k, ∑ env : LowEnv P k κ,
          ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            E a b * (if env s = none then
              ∑ u : TC.Dat k, v (o, ref, Function.update env s (some (slotLab P s (tagE u b)))) *
                star (v (o, ref, Function.update env s (some (slotLab P s (tagE u a)))))
            else 0) := by
        conv_lhs =>
          arg 2; ext a; rw [Finset.sum_comm]
          arg 2; ext o; rw [Finset.sum_comm]
          arg 2; ext ref; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ref _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ref _ =>
          Finset.sum_congr rfl fun env _ => ?_
        split_ifs with hs
        · simp_rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext a; rw [Finset.sum_comm]
          exact Finset.sum_comm
        · simp

private theorem slotOp_adj_mul_one_kron_apply'
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (s : Fin P.L)
    (N : CMatrix (LC.Ref k × LowEnv P k κ))
    (x₁ x₂ : Fin D) (m₁ m₂ : P.Mem) (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ) :
    ((LC.slotOp P (LC.Ref k) VA VB s)ᴴ * ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *
        LC.slotOp P (LC.Ref k) VA VB s) ((x₁, m₁), r₁, e₁) ((x₂, m₂), r₂, e₂) =
      if m₁ = m₂ ∧ e₁ s = none ∧ e₂ s = none then
        ∑ l₁ : LC.Lab1 k κ ⊕ LC.Lab1 k κ, ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
          N (r₁, Function.update e₁ s (some l₁)) (r₂, Function.update e₂ s (some l₂)) *
            ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l₁)ᴴ *
              P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l₂) x₁ x₂
      else 0 := by
  let S_s := LC.slotOp P (LC.Ref k) VA VB s
  let K_s := P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := LC.Ref k)]
  have hmid : ∀ (x' : Fin D) (m' : P.Mem) (r' : LC.Ref k) (e' : LowEnv P k κ),
      (((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) * LC.slotOp P (LC.Ref k) VA VB s) ((x', m'), r', e') ((x₂, m₂), r₂, e₂) =
        if m' = m₂ ∧ e₂ s = none then
          ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
            N (r', e') (r₂, Function.update e₂ s (some l₂)) * K_s l₂ x' x₂
        else 0 := by
    intro x' m' r' e'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∀ (y : Fin D × P.Mem) (q : LC.Ref k × LowEnv P k κ),
        ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) ((x', m'), r', e') (y, q) *
          LC.slotOp P (LC.Ref k) VA VB s (y, q) ((x₂, m₂), r₂, e₂) =
        if y = (x', m') then N (r', e') q * S_s ((x', m'), q) ((x₂, m₂), r₂, e₂) else 0 := by
      intro y q
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hy : (x', m') = y
      · subst hy; simp [S_s]
      · simp [hy, Ne.symm hy]
    simp_rw [hstep]
    rw [Finset.sum_eq_single (x', m')]
    · simp only [if_true]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · simp only [S_s, LC.slotOp_apply]
        by_cases hme : m' = m₂ ∧ e₂ s = none
        · obtain ⟨hm, he₂⟩ := hme
          rw [if_pos ⟨hm, he₂⟩]
          refine (sum_eq_sum_of_injective (fun l₂ => Function.update e₂ s (some l₂))
            (fun l₁ l₂ h => Option.some.inj (by simpa using congrFun h s)) _ ?_).trans ?_
          · intro e'' hnot
            split_ifs with hcond
            · cases hl : e'' s with
              | none => simp
              | some l₂ =>
                exact absurd ((env_eq_update_iff he₂).mp ⟨hcond.2.2, hl⟩) (hnot l₂)
            · simp
          · refine Finset.sum_congr rfl fun l₂ _ => ?_
            obtain ⟨hupd, hval⟩ := (env_eq_update_iff (x := l₂) he₂).mpr rfl
            rw [if_pos ⟨hm, trivial, hupd⟩, hval, Option.elim_some]
        · rw [if_neg hme]
          refine Finset.sum_eq_zero fun e'' _ => ?_
          split_ifs with hcond
          · exfalso
            apply hme
            refine ⟨hcond.1, ?_⟩
            have := congrFun hcond.2.2 s
            rw [Function.update_self] at this
            exact this.symm
          · simp
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun e'' _ => by simp [S_s, LC.slotOp_apply, hr']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro y _ hy; simp [hy]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [hmid]
  by_cases hcond : m₁ = m₂ ∧ e₁ s = none ∧ e₂ s = none
  · obtain ⟨rfl, he₁, he₂⟩ := hcond
    rw [if_pos ⟨rfl, he₁, he₂⟩]
    have houter' : ∀ x' : Fin D,
        ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
          S_sᴴ ((x₁, m₁), r₁, e₁) ((x', m'), r', e') *
            (if m' = m₁ ∧ e₂ s = none then
              ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                N (r', e') (r₂, Function.update e₂ s (some l₂)) * K_s l₂ x' x₂
            else 0) =
        ∑ l₁ : LC.Lab1 k κ ⊕ LC.Lab1 k κ, ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
          N (r₁, Function.update e₁ s (some l₁)) (r₂, Function.update e₂ s (some l₂)) *
            (star (K_s l₁ x' x₁) * K_s l₂ x' x₂) := by
      intro x'
      rw [Finset.sum_eq_single m₁]
      · simp only [he₂, and_self, if_true]
        rw [Finset.sum_eq_single r₁]
        · refine (sum_eq_sum_of_injective (fun l₁ => Function.update e₁ s (some l₁))
            (fun l₁ l₂ h => Option.some.inj (by simpa using congrFun h s)) _ ?_).trans ?_
          · intro e' hnot
            simp only [S_s, Matrix.conjTranspose_apply, LC.slotOp_apply]
            split_ifs with hc
            · cases hl : e' s with
              | none => simp
              | some l₁ =>
                exact False.elim (hnot l₁ ((env_eq_update_iff he₁).mp ⟨hc.2.2, hl⟩))
            · simp
          · refine Finset.sum_congr rfl fun l₁ _ => ?_
            obtain ⟨hupd, hval⟩ := (env_eq_update_iff (x := l₁) he₁).mpr rfl
            simp only [S_s, K_s, Matrix.conjTranspose_apply, LC.slotOp_apply,
              hupd, and_self, if_true, hval, Option.elim_some, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l₂ _ => by ring
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun e' _ => by
            simp [S_s, Matrix.conjTranspose_apply, LC.slotOp_apply, hr']
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro m' _ hm'; simp [hm']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hrearr :
        ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
          S_sᴴ ((x₁, m₁), r₁, e₁) ((x', m'), r', e') *
            (if m' = m₁ ∧ e₂ s = none then
              ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                N (r', e') (r₂, Function.update e₂ s (some l₂)) * K_s l₂ x' x₂
            else 0) =
        ∑ l₁ : LC.Lab1 k κ ⊕ LC.Lab1 k κ, ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
          N (r₁, Function.update e₁ s (some l₁)) (r₂, Function.update e₂ s (some l₂)) *
            ((K_s l₁)ᴴ * K_s l₂) x₁ x₂ := by
      simp_rw [houter']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [← Finset.mul_sum]
      rfl
    simpa only [Fintype.sum_prod_type] using hrearr
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
    simp only [S_s, Matrix.conjTranspose_apply, LC.slotOp_apply]
    split_ifs with h1 h2
    · exfalso
      apply hcond
      refine ⟨h1.1.symm.trans h2.1, ?_, h2.2⟩
      have := congrFun h1.2.2 s
      rw [Function.update_self] at this
      exact this.symm
    · simp
    · simp
    · simp

private theorem box1_kraus_tagP_adj_mul_tagP_low (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (j v j' v' : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagP j v))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagP j' v') =
      if v = v' then
        (star (Real.sqrt (1 - η) : ℂ) * star ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
          ((Real.sqrt (1 - η) : ℂ) * ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
          S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j j' 1)
      else 0 := by
  rw [LC.kraus_box1_tagP, LC.kraus_box1_tagP]
  simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_one, TC.Sectors.coreOp_mul_coreOp, mul_one,
    Matrix.single_mul_single_same]
  by_cases hv : v = v'
  · subst hv
    rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
    congr 1; rw [star_mul']; ring
  · rw [if_neg hv, Matrix.single_mul_single_of_ne _ _ _ _ hv, TC.Sectors.coreOp_zero_right,
      smul_zero]

private theorem box1_kraus_tagC_adj_mul_tagC_low (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (u a u' a' : TC.Dat k) :
    ((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagC u' a') =
      if a = a' then
        (star (Real.sqrt (1 - η) : ℂ) *
            star ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
          ((Real.sqrt (1 - η) : ℂ) *
            ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
          S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1)
      else 0 := by
  rw [LC.kraus_box1_tagC, LC.kraus_box1_tagC]
  simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one, single_mul_single_fin2_low]
  have hmat : ∀ h : Fin 2,
      ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
          ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a' u' 1) =
        if a = a' then Matrix.single u u' 1 else 0 := by
    intro h
    have hu : (T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k)) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
    calc Matrix.single u a (1 : ℂ) * (T.get h : CMatrix (TC.Dat k))ᴴ *
            ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a' u' 1)
        = Matrix.single u a (1 : ℂ) *
            ((T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k))) *
            Matrix.single a' u' 1 := by simp only [Matrix.mul_assoc]
      _ = Matrix.single u a (1 : ℂ) * Matrix.single a' u' 1 := by rw [hu, Matrix.mul_one]
      _ = if a = a' then Matrix.single u u' 1 else 0 := by
          split_ifs with ha
          · subst ha; rw [Matrix.single_mul_single_same, mul_one]
          · exact Matrix.single_mul_single_of_ne _ _ _ _ ha _
  have hsum :
      ∑ h' : Fin 2, ∑ h : Fin 2,
        S.coreOp (Matrix.single .one .one 1) (if h = h' then Matrix.single h h' 1 else 0)
          (((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
            ((T.get h' : CMatrix (TC.Dat k)) * Matrix.single a' u' 1)) =
      if a = a' then S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) else 0 := by
    calc ∑ h' : Fin 2, ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1) (if h = h' then Matrix.single h h' 1 else 0)
            (((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
              ((T.get h' : CMatrix (TC.Dat k)) * Matrix.single a' u' 1))
        = ∑ h' : Fin 2,
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h' h' 1)
              (if a = a' then Matrix.single u u' 1 else 0) := by
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.sum_eq_single h']
          · rw [if_pos rfl, hmat h']
          · intro h _ hh; rw [if_neg hh, TC.Sectors.coreOp_zero_mid]
          · intro h0; exact absurd (Finset.mem_univ h') h0
      _ = S.coreOp (Matrix.single .one .one 1) 1 (if a = a' then Matrix.single u u' 1 else 0) := by
          rw [← coreOp_sum_mid_low, Matrix.sum_single_one]
      _ = if a = a' then S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u' 1) else 0 := by
          split_ifs <;> simp [TC.Sectors.coreOp_zero_right]
  simp_rw [← Finset.smul_sum]
  rw [smul_smul, hsum]
  split_ifs
  · congr 1; rw [star_mul']; ring
  · simp

private theorem krausOf_envBox_iso {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β]
    [DecidableEq β] {γ : Type} [Fintype γ] [DecidableEq γ] (B : TC.EnvBox α β γ) (l : γ) :
    TC.krausOf B.iso l = B.kraus l := by
  ext x y; rw [TC.krausOf_apply, TC.EnvBox.iso_apply]

private theorem sum_diag_avAt_eq {f g : TC.Dat k → ℂ} (c : ℂ) :
    ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
      (if v₁ = v₂ then (2 ^ k : ℂ)⁻¹ * ∑ v : TC.Dat k, f v else 0) * (if v₁ = v₂ then c else 0) =
    ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
      f v₁ * (if v₁ = v₂ then c else 0) := by
  have h1 : ∀ v₁ : TC.Dat k,
      ∑ v₂ : TC.Dat k, (if v₁ = v₂ then (2 ^ k : ℂ)⁻¹ * ∑ v : TC.Dat k, f v else 0) *
        (if v₁ = v₂ then c else 0) =
      (2 ^ k : ℂ)⁻¹ * (∑ v : TC.Dat k, f v) * c := by
    intro v₁
    rw [Finset.sum_eq_single v₁]
    · simp
    · intro v₂ _ hv₂; simp [hv₂.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have h2 : ∀ v₁ : TC.Dat k,
      ∑ v₂ : TC.Dat k, f v₁ * (if v₁ = v₂ then c else 0) = f v₁ * c := by
    intro v₁
    rw [Finset.sum_eq_single v₁]
    · simp
    · intro v₂ _ hv₂; simp [hv₂.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [h1, h2]
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, TC.card_dat,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  calc (2 ^ k : ℂ) * ((2 ^ k : ℂ)⁻¹ * (∑ v : TC.Dat k, f v)) * c
      = ((2 ^ k : ℂ) * (2 ^ k : ℂ)⁻¹) * ((∑ v : TC.Dat k, f v) * c) := by ring
    _ = (∑ v : TC.Dat k, f v) * c := by rw [mul_inv_cancel₀ hne, one_mul]
    _ = ∑ v : TC.Dat k, f v * c := Finset.sum_mul ..

set_option maxHeartbeats 800000 in
/-- **One-slot fresh-half averaging**: for any test `M` on `Ref × Env` supported on the tagged
block of slot `s`, pulling `1 ⊗ M` back through `slotOp s` gives the same operator as pulling back
`1 ⊗ av_{O_s} M`.  Holds for all `pA, ηA, pB, ηB, r : ℝ` and all `θ`. -/
theorem slotOp_conjTranspose_mul_avAt (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (θ : LC.Theta1 k κ)
    (s : Fin P.L) (M : CMatrix (LC.Ref k × LowEnv P k κ))
    (hM : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * M * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = M) :
    (LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s)ᴴ *
        ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ M) *
        LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s =
      (LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s)ᴴ *
        ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ (refEnvRegs P.L k κ).avAt (Oreg s) M) *
        LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s := by
  have hM_zero : ∀ q₁ q₂ : LC.Ref k × LowEnv P k κ,
      (((refEnvRegs P.L k κ).lens (Oreg s)).get q₁ = none ∨
        ((refEnvRegs P.L k κ).lens (Oreg s)).get q₂ = none) → M q₁ q₂ = 0 := by
    intro q₁ q₂ hnone
    rw [← hM]
    rcases hnone with h1 | h2
    · rw [Matrix.mul_assoc]; exact TC.Lens.op_mul_apply_of_get_eq_none h1 1 _ q₂
    · exact TC.Lens.mul_op_apply_of_get_eq_none h2 1 _ q₁
  have hslot_eq : ∀ (N : CMatrix (LC.Ref k × LowEnv P k κ)),
      (∀ q₁ q₂, (((refEnvRegs P.L k κ).lens (Oreg s)).get q₁ = none ∨
        ((refEnvRegs P.L k κ).lens (Oreg s)).get q₂ = none) → N q₁ q₂ = 0) →
      ∀ x₁ x₂ m₁ m₂ r₁ r₂ e₁ e₂,
      ((LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s)ᴴ *
          ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *
          LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s)
        ((x₁, m₁), r₁, e₁) ((x₂, m₂), r₂, e₂) =
      if m₁ = m₂ ∧ e₁ s = none ∧ e₂ s = none then
        let bx := if P.pattern s then LC.boxB1 S pB ηB r θ else LC.boxA1 S pA ηA θ
        (∑ j₁ : TC.Dat k, ∑ j₂ : TC.Dat k, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
          N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
            (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₂)))) *
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂) +
        (∑ u₁ : TC.Dat k, ∑ u₂ : TC.Dat k, ∑ a₁ : TC.Dat k, ∑ a₂ : TC.Dat k,
          N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
            (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₂)))) *
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂)
      else 0 := by
    intro N hN x₁ x₂ m₁ m₂ r₁ r₂ e₁ e₂
    rw [slotOp_adj_mul_one_kron_apply']
    by_cases hcond : m₁ = m₂ ∧ e₁ s = none ∧ e₂ s = none
    · rw [if_pos hcond, if_pos hcond]
      generalize hbx : (if P.pattern s then LC.boxB1 S pB ηB r θ else LC.boxA1 S pA ηA θ) = bx
      have hK_eq : ∀ l : LC.Lab1 k κ,
          P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
            (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) s (slotLab P s l) = bx.kraus l := by
        intro l
        cases hs : P.pattern s <;>
          simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, slotLab, ← hbx, hs]
      have hK_other : ∀ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
          (∀ l₀, l ≠ slotLab P s l₀) →
          P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
            (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) s l = 0 := by
        intro l hne
        cases hs : P.pattern s
        · cases l with
          | inl la => exact absurd (by simp [slotLab, hs]) (hne la)
          | inr lb => simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hs]
        · cases l with
          | inl la => simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hs]
          | inr lb => exact absurd (by simp [slotLab, hs]) (hne lb)
      have hred_sum : ∀ (g : (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → ℂ),
          (∀ l, (∀ l₀, l ≠ slotLab P s l₀) → g l = 0) →
          ∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ, g l = ∑ l₀ : LC.Lab1 k κ, g (slotLab P s l₀) :=
        fun g hg => sum_eq_sum_of_injective (slotLab P s) (slotLab_injective P s) g hg
      have hN_nonTag : ∀ (r' : LC.Ref k) (e' : LowEnv P k κ) (l : LC.Lab1 k κ),
          (∀ j v, l ≠ .tagP j v) → (∀ u a, l ≠ .tagC u a) →
          ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', Function.update e' s (some (slotLab P s l))) = none := by
        intro r' e' l h1 h2
        change (Function.update e' s (some (slotLab P s l)) s).bind
          (TC.HasData.outField (k := k)).get = none
        rw [Function.update_self, Option.bind_some, outField_get_slotLab]
        cases l with
        | tagP j v => exact absurd rfl (h1 j v)
        | tagC u a => exact absurd rfl (h2 u a)
        | core _ _ => rfl
        | fail _ => rfl
        | idle => rfl
        | bot => rfl
        | unused => rfl
      rw [hred_sum _ fun l₁ hl₁ => Finset.sum_eq_zero fun l₂ _ => by
        rw [hK_other l₁ hl₁, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_apply, mul_zero]]
      have hstep2 : ∀ l₁ : LC.Lab1 k κ,
          ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
            N (r₁, Function.update e₁ s (some (slotLab P s l₁)))
              (r₂, Function.update e₂ s (some l₂)) *
            ((P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
                (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) s (slotLab P s l₁))ᴴ *
              P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
                (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) s l₂) x₁ x₂ =
          ∑ l₂ : LC.Lab1 k κ,
            N (r₁, Function.update e₁ s (some (slotLab P s l₁)))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus l₁)ᴴ * bx.kraus l₂) x₁ x₂ := by
        intro l₁
        rw [hred_sum _ fun l₂ hl₂ => by
          rw [hK_other l₂ hl₂, Matrix.mul_zero, Matrix.zero_apply, mul_zero]]
        simp_rw [hK_eq]
      simp_rw [hstep2]
      rw [LC.Lab1.sum_univ]
      have hdrop1 : ∀ l₁ : LC.Lab1 k κ, (∀ j v, l₁ ≠ .tagP j v) → (∀ u a, l₁ ≠ .tagC u a) →
          ∑ l₂ : LC.Lab1 k κ,
            N (r₁, Function.update e₁ s (some (slotLab P s l₁)))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus l₁)ᴴ * bx.kraus l₂) x₁ x₂ = 0 := fun l₁ hp hc =>
        Finset.sum_eq_zero fun l₂ _ => by
          rw [hN _ _ (Or.inl (hN_nonTag r₁ e₁ l₁ hp hc)), zero_mul]
      rw [show (∑ x, ∑ y, ∑ l₂, N (r₁, Function.update e₁ s (some (slotLab P s (.core x y))))
            (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.core x y))ᴴ * bx.kraus l₂) x₁ x₂) = 0 from
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hdrop1 _ (by simp) (by simp),
        show (∑ u, ∑ l₂, N (r₁, Function.update e₁ s (some (slotLab P s (.fail u))))
            (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.fail u))ᴴ * bx.kraus l₂) x₁ x₂) = 0 from
          Finset.sum_eq_zero fun u _ => hdrop1 _ (by simp) (by simp),
        hdrop1 .idle (by simp) (by simp), hdrop1 .bot (by simp) (by simp),
        hdrop1 .unused (by simp) (by simp)]
      simp only [add_zero]
      have hP_row : ∀ j₁ v₁ : TC.Dat k,
          ∑ l₂ : LC.Lab1 k κ,
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus l₂) x₁ x₂ =
          ∑ j₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₂)))) *
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂ := by
        intro j₁ v₁
        rw [LC.Lab1.sum_univ]
        have hdropC : ∀ u₂ a₂ : TC.Dat k,
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagC u₂ a₂)) = 0 := by
          intro u₂ a₂
          cases hp : P.pattern s <;>
            simp only [← hbx, hp, if_true, Bool.false_eq_true, if_false, LC.boxA1, LC.boxB1] <;>
            exact box1_kraus_tagP_adj_mul_tagC _ _ _ _ _ _ _ _ _ _ _
        simp only [hdropC, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        have hdn : ∀ l₂ : LC.Lab1 k κ, (∀ j v, l₂ ≠ .tagP j v) → (∀ u a, l₂ ≠ .tagC u a) →
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus l₂) x₁ x₂ = 0 := fun l₂ hp hc => by
          rw [hN _ _ (Or.inr (hN_nonTag r₂ e₂ l₂ hp hc)), zero_mul]
        rw [show (∑ x, ∑ y, N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.core x y)))) *
              ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.core x y)) x₁ x₂) = 0 from
            Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hdn _ (by simp) (by simp),
          show (∑ u, N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.fail u)))) *
              ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.fail u)) x₁ x₂) = 0 from
            Finset.sum_eq_zero fun u _ => hdn _ (by simp) (by simp),
          hdn .idle (by simp) (by simp), hdn .bot (by simp) (by simp),
          hdn .unused (by simp) (by simp)]
        simp only [add_zero]
      have hC_row : ∀ u₁ a₁ : TC.Dat k,
          ∑ l₂ : LC.Lab1 k κ,
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus l₂) x₁ x₂ =
          ∑ u₂ : TC.Dat k, ∑ a₂ : TC.Dat k,
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₂)))) *
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂ := by
        intro u₁ a₁
        rw [LC.Lab1.sum_univ]
        have hdropP : ∀ j₂ v₂ : TC.Dat k,
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagP j₂ v₂)) = 0 := by
          intro j₂ v₂
          cases hp : P.pattern s <;>
            simp only [← hbx, hp, if_true, Bool.false_eq_true, if_false, LC.boxA1, LC.boxB1] <;>
            exact box1_kraus_tagC_adj_mul_tagP _ _ _ _ _ _ _ _ _ _ _
        simp only [hdropP, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        have hdn : ∀ l₂ : LC.Lab1 k κ, (∀ j v, l₂ ≠ .tagP j v) → (∀ u a, l₂ ≠ .tagC u a) →
            N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s l₂))) *
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus l₂) x₁ x₂ = 0 := fun l₂ hp hc => by
          rw [hN _ _ (Or.inr (hN_nonTag r₂ e₂ l₂ hp hc)), zero_mul]
        rw [show (∑ x, ∑ y, N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.core x y)))) *
              ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.core x y)) x₁ x₂) = 0 from
            Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hdn _ (by simp) (by simp),
          show (∑ u, N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.fail u)))) *
              ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.fail u)) x₁ x₂) = 0 from
            Finset.sum_eq_zero fun u _ => hdn _ (by simp) (by simp),
          hdn .idle (by simp) (by simp), hdn .bot (by simp) (by simp),
          hdn .unused (by simp) (by simp)]
        simp only [add_zero]
      simp_rw [hP_row, hC_row]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j₁ _ => ?_
        exact Finset.sum_comm (f := fun v₁ j₂ => ∑ v₂ : TC.Dat k,
          N (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
            (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₂)))) *
            ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂)
      · refine Finset.sum_congr rfl fun u₁ _ => ?_
        exact Finset.sum_comm (f := fun a₁ u₂ => ∑ a₂ : TC.Dat k,
          N (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
            (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₂)))) *
            ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂)
    · rw [if_neg hcond, if_neg hcond]
  have hav_zero : ∀ q₁ q₂ : LC.Ref k × LowEnv P k κ,
      (((refEnvRegs P.L k κ).lens (Oreg s)).get q₁ = none ∨
        ((refEnvRegs P.L k κ).lens (Oreg s)).get q₂ = none) →
      (refEnvRegs P.L k κ).avAt (Oreg s) M q₁ q₂ = 0 := by
    intro q₁ q₂ hnone
    rcases hnone with h1 | h2
    · rw [(refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_left h1]
      split_ifs
      · exact hM_zero q₁ q₂ (Or.inl h1)
      · rfl
    · rw [(refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_right h2]
      split_ifs
      · exact hM_zero q₁ q₂ (Or.inr h2)
      · rfl
  ext ⟨⟨x₁, m₁⟩, r₁, e₁⟩ ⟨⟨x₂, m₂⟩, r₂, e₂⟩
  rw [hslot_eq M hM_zero, hslot_eq _ hav_zero]
  by_cases hcond : m₁ = m₂ ∧ e₁ s = none ∧ e₂ s = none
  · rw [if_pos hcond, if_pos hcond]
    let bx := if P.pattern s then LC.boxB1 S pB ηB r θ else LC.boxA1 S pA ηA θ
    have hgetP : ∀ (ref : LC.Ref k) (env : LowEnv P k κ) (j v : TC.Dat k),
        ((refEnvRegs P.L k κ).lens (Oreg s)).get (ref, Function.update env s (some (slotLab P s (.tagP j v)))) = some v := by
      intro ref env j v
      change (Function.update env s (some (slotLab P s (.tagP j v))) s).bind
        (TC.HasData.outField (k := k)).get = some v
      rw [Function.update_self, Option.bind_some, outField_get_slotLab]; rfl
    have hsetP : ∀ (ref : LC.Ref k) (env : LowEnv P k κ) (j v v' : TC.Dat k),
        ((refEnvRegs P.L k κ).lens (Oreg s)).set (ref, Function.update env s (some (slotLab P s (.tagP j v)))) v' =
          (ref, Function.update env s (some (slotLab P s (.tagP j v')))) := by
      intro ref env j v v'
      change (ref, Function.update (Function.update env s (some (slotLab P s (.tagP j v)))) s
        ((Function.update env s (some (slotLab P s (.tagP j v))) s).map
          fun l => (TC.HasData.outField (k := k)).set l v')) = _
      rw [Function.update_self, Option.map_some, Function.update_idem]
      congr 1; congr 1; congr 1
      cases hp : P.pattern s <;>
        simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    have hgetC : ∀ (ref : LC.Ref k) (env : LowEnv P k κ) (u a : TC.Dat k),
        ((refEnvRegs P.L k κ).lens (Oreg s)).get (ref, Function.update env s (some (slotLab P s (.tagC u a)))) = some a := by
      intro ref env u a
      change (Function.update env s (some (slotLab P s (.tagC u a))) s).bind
        (TC.HasData.outField (k := k)).get = some a
      rw [Function.update_self, Option.bind_some, outField_get_slotLab]; rfl
    have hsetC : ∀ (ref : LC.Ref k) (env : LowEnv P k κ) (u a a' : TC.Dat k),
        ((refEnvRegs P.L k κ).lens (Oreg s)).set (ref, Function.update env s (some (slotLab P s (.tagC u a)))) a' =
          (ref, Function.update env s (some (slotLab P s (.tagC u a')))) := by
      intro ref env u a a'
      change (ref, Function.update (Function.update env s (some (slotLab P s (.tagC u a)))) s
        ((Function.update env s (some (slotLab P s (.tagC u a))) s).map
          fun l => (TC.HasData.outField (k := k)).set l a')) = _
      rw [Function.update_self, Option.map_some, Function.update_idem]
      congr 1; congr 1; congr 1
      cases hp : P.pattern s <;>
        simp [slotLab, hp, TC.HasData.outField, TC.Lens.sum, LC.Lab1.outLens]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      have hKP : ∃ c : ℂ, ∀ v₁ v₂ : TC.Dat k,
          ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂ = if v₁ = v₂ then c else 0 := by
        cases hp : P.pattern s
        · refine ⟨((star (Real.sqrt (1 - ηA) : ℂ) * star ((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            ((Real.sqrt (1 - ηA) : ℂ) * ((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
            S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j₁ j₂ 1)) x₁ x₂, fun v₁ v₂ => ?_⟩
          simp only [bx, hp, Bool.false_eq_true, if_false, LC.boxA1, box1_kraus_tagP_adj_mul_tagP_low]
          split_ifs <;> rfl
        · refine ⟨((star (Real.sqrt (1 - ηB) : ℂ) * star ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            ((Real.sqrt (1 - ηB) : ℂ) * ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
            S.coreOp (Matrix.single .zero .zero 1) 1 (Matrix.single j₁ j₂ 1)) x₁ x₂, fun v₁ v₂ => ?_⟩
          simp only [bx, hp, if_true, LC.boxB1, box1_kraus_tagP_adj_mul_tagP_low]
          split_ifs <;> rfl
      obtain ⟨c, hc⟩ := hKP
      have hL : ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            M (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₂)))) *
              ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂ =
          ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            M (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₁)))) *
              (if v₁ = v₂ then c else 0) :=
        Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by
          rw [hc v₁ v₂]; by_cases hv : v₁ = v₂ <;> simp [hv]
      have hR : ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            (refEnvRegs P.L k κ).avAt (Oreg s) M
              (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v₂)))) *
              ((bx.kraus (.tagP j₁ v₁))ᴴ * bx.kraus (.tagP j₂ v₂)) x₁ x₂ =
          ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            (if v₁ = v₂ then (2 ^ k : ℂ)⁻¹ * ∑ v : TC.Dat k,
              M (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v))))
                (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v)))) else 0) *
              (if v₁ = v₂ then c else 0) :=
        Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by
          rw [hc v₁ v₂,
            (refEnvRegs P.L k κ).avAt_apply_of_get (hgetP r₁ e₁ j₁ v₁) (hgetP r₂ e₂ j₂ v₂)]
          simp_rw [hsetP]
      rw [hL, hR]
      exact (sum_diag_avAt_eq (k := k) (f := fun v =>
        M (r₁, Function.update e₁ s (some (slotLab P s (.tagP j₁ v))))
          (r₂, Function.update e₂ s (some (slotLab P s (.tagP j₂ v))))) (g := fun _ => 0) c).symm
    · refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      have hKC : ∃ c : ℂ, ∀ a₁ a₂ : TC.Dat k,
          ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂ = if a₁ = a₂ then c else 0 := by
        cases hp : P.pattern s
        · refine ⟨((star (Real.sqrt (1 - ηA) : ℂ) *
              star ((Real.sqrt 1 : ℂ) * (Real.sqrt pA : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            ((Real.sqrt (1 - ηA) : ℂ) *
              ((Real.sqrt 1 : ℂ) * (Real.sqrt pA : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u₁ u₂ 1)) x₁ x₂, fun a₁ a₂ => ?_⟩
          simp only [bx, hp, Bool.false_eq_true, if_false, LC.boxA1, box1_kraus_tagC_adj_mul_tagC_low]
          split_ifs <;> rfl
        · refine ⟨((star (Real.sqrt (1 - ηB) : ℂ) *
              star ((Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
            ((Real.sqrt (1 - ηB) : ℂ) *
              ((Real.sqrt r : ℂ) * (Real.sqrt pB : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹))) •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u₁ u₂ 1)) x₁ x₂, fun a₁ a₂ => ?_⟩
          simp only [bx, hp, if_true, LC.boxB1, box1_kraus_tagC_adj_mul_tagC_low]
          split_ifs <;> rfl
      obtain ⟨c, hc⟩ := hKC
      have hL : ∑ a₁ : TC.Dat k, ∑ a₂ : TC.Dat k,
            M (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₂)))) *
              ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂ =
          ∑ a₁ : TC.Dat k, ∑ a₂ : TC.Dat k,
            M (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₁)))) *
              (if a₁ = a₂ then c else 0) :=
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by
          rw [hc a₁ a₂]; by_cases ha : a₁ = a₂ <;> simp [ha]
      have hR : ∑ a₁ : TC.Dat k, ∑ a₂ : TC.Dat k,
            (refEnvRegs P.L k κ).avAt (Oreg s) M
              (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a₁))))
              (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a₂)))) *
              ((bx.kraus (.tagC u₁ a₁))ᴴ * bx.kraus (.tagC u₂ a₂)) x₁ x₂ =
          ∑ a₁ : TC.Dat k, ∑ a₂ : TC.Dat k,
            (if a₁ = a₂ then (2 ^ k : ℂ)⁻¹ * ∑ a : TC.Dat k,
              M (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a))))
                (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a)))) else 0) *
              (if a₁ = a₂ then c else 0) :=
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by
          rw [hc a₁ a₂,
            (refEnvRegs P.L k κ).avAt_apply_of_get (hgetC r₁ e₁ u₁ a₁) (hgetC r₂ e₂ u₂ a₂)]
          simp_rw [hsetC]
      rw [hL, hR]
      exact (sum_diag_avAt_eq (k := k) (f := fun a =>
        M (r₁, Function.update e₁ s (some (slotLab P s (.tagC u₁ a))))
          (r₂, Function.update e₂ s (some (slotLab P s (.tagC u₂ a))))) (g := fun _ => 0) c).symm
  · rw [if_neg hcond, if_neg hcond]

private theorem slotOp_adj_mul_of_supp (VA : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ)
    (VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {s j : Fin P.L} (hsj : (s : ℕ) + 1 ≤ (j : ℕ))
    (N : CMatrix (LC.Ref k × LowEnv P k κ))
    (hSupp : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ), N (r₁, e₁) (r₂, e₂) =
      if ∀ i : Fin P.L, (s : ℕ) + 1 ≤ (i : ℕ) → e₁ i = e₂ i then
        N (r₁, fun i => if (i : ℕ) < (s : ℕ) + 1 then e₁ i else none)
          (r₂, fun i => if (i : ℕ) < (s : ℕ) + 1 then e₂ i else none)
      else 0) :
    (LC.slotOp P (LC.Ref k) VA VB j)ᴴ * ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *
        LC.slotOp P (LC.Ref k) VA VB j =
      ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) * LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j := by
  ext ⟨⟨x₁, m₁⟩, r₁, e₁⟩ ⟨⟨x₂, m₂⟩, r₂, e₂⟩
  rw [slotOp_adj_mul_one_kron_apply', LC.blankProj, Matrix.mul_diagonal]
  by_cases hme : m₁ = m₂ ∧ e₁ j = none ∧ e₂ j = none
  · obtain ⟨rfl, he₁, he₂⟩ := hme
    rw [if_pos ⟨rfl, he₁, he₂⟩, if_pos he₂, mul_one]
    have hN_eq : ∀ l₁ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
        N (r₁, Function.update e₁ j (some l₁)) (r₂, Function.update e₂ j (some l₂)) =
          if l₁ = l₂ then N (r₁, e₁) (r₂, e₂) else 0 := by
      intro l₁ l₂
      by_cases hl : l₁ = l₂
      · subst hl
        rw [if_pos rfl, hSupp r₁ r₂ (Function.update e₁ j (some l₁)) (Function.update e₂ j (some l₁)),
          hSupp r₁ r₂ e₁ e₂]
        have hcond_iff : (∀ i : Fin P.L, (s : ℕ) + 1 ≤ (i : ℕ) →
              Function.update e₁ j (some l₁) i = Function.update e₂ j (some l₁) i) ↔
            (∀ i : Fin P.L, (s : ℕ) + 1 ≤ (i : ℕ) → e₁ i = e₂ i) := by
          constructor <;> intro h i hi
          · by_cases hij : i = j
            · subst hij; rw [he₁, he₂]
            · simpa [Function.update_of_ne hij] using h i hi
          · by_cases hij : i = j
            · subst hij; simp
            · simpa [Function.update_of_ne hij] using h i hi
        refine if_congr hcond_iff ?_ rfl
        have htr : ∀ e : LowEnv P k κ,
            (fun i : Fin P.L => if (i : ℕ) < (s : ℕ) + 1 then Function.update e j (some l₁) i else none) =
            (fun i : Fin P.L => if (i : ℕ) < (s : ℕ) + 1 then e i else none) := by
          intro e; funext i
          split_ifs with hi
          · exact Function.update_of_ne (fun hij => by subst hij; omega) _ _
          · rfl
        rw [htr e₁, htr e₂]
      · rw [if_neg hl, hSupp r₁ r₂ (Function.update e₁ j (some l₁)) (Function.update e₂ j (some l₂)),
          if_neg]
        intro h
        have := h j hsj
        simp [hl] at this
    simp_rw [hN_eq]
    have hcollapse :
        ∑ l₁ : LC.Lab1 k κ ⊕ LC.Lab1 k κ, ∑ l₂ : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
          (if l₁ = l₂ then N (r₁, e₁) (r₂, e₂) else 0) *
            ((P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l₁)ᴴ *
              P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l₂) x₁ x₂ =
        N (r₁, e₁) (r₂, e₂) *
          (∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
            (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l)ᴴ *
              P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l) x₁ x₂ := by
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_eq_single l₁]
      · simp
      · intro l₂ _ hl₂; simp [Ne.symm hl₂]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hcollapse, TC.Protocol.slotKraus,
      TC.Protocol.boxKraus_complete _ _ (TC.krausOf_complete hA) (TC.krausOf_complete hB)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases hx : x₁ = x₂ <;> simp [hx]
  · rw [if_neg hme]
    by_cases hm : m₁ = m₂
    · by_cases he₂ : e₂ j = none
      · have he₁ : e₁ j ≠ none := fun h => hme ⟨hm, h, he₂⟩
        rw [if_pos he₂, mul_one, Matrix.kroneckerMap_apply, hSupp r₁ r₂ e₁ e₂, if_neg]
        · simp
        · intro h; exact he₁ ((h j hsj).trans he₂)
      · rw [if_neg he₂, mul_zero]
    · rw [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (by simp [hm]), zero_mul, zero_mul]

/-- **Centering by fresh-half averaging** (used for Lemma 9 / `LAppLemma9` / `LCBackward`): any
test `M` on the tagged block of slot `s` with `av_{O_s} M = 0` is centered at slot `s`
(`S_sᴴ (1 ⊗ M) S_s = 0`). -/
theorem slotOp_conjTranspose_mul_centered (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (θ : LC.Theta1 k κ) (s : Fin P.L) (M : CMatrix (LC.Ref k × LowEnv P k κ))
    (hM : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * M * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = M)
    (hav : (refEnvRegs P.L k κ).avAt (Oreg s) M = 0) :
    (LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s)ᴴ *
        ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ M) *
        LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso s = 0 := by
  simp [slotOp_conjTranspose_mul_avAt P S pA ηA pB ηB r θ s M hM, hav]

/-- **Expectation of a test up to slot `s` averages over the untouched fresh half `O_s`**: for
isometric regime-1 boxes, any test `M` supported on `Ref` and slots `≤ s` (definitionally
`LC.SuppLE s M`) and living on the tagged block of `s` has the same expectation in `LC.final` as
`av_{O_s} M`. -/
theorem fresh_expect_eq_avAt (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) (s : Fin P.L)
    (M : CMatrix (LC.Ref k × LowEnv P k κ))
    (hSupp : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ), M (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        M (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none)
      else 0)
    (hM : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * M * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = M)
    (φ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let v := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso φ
    star v ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ M) *ᵥ v) =
      star v ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
        (refEnvRegs P.L k κ).avAt (Oreg s) M) *ᵥ v) := by
  let VA := (LC.boxA1 S pA ηA θ).iso
  let VB := (LC.boxB1 S pB ηB r θ).iso
  have hA : VAᴴ * VA = 1 := LC.boxA1_iso S hpA hηA θ
  have hB : VBᴴ * VB = 1 := LC.boxB1_iso S hpB hηB hr θ
  have hcancel : ∀ (N : CMatrix (LC.Ref k × LowEnv P k κ)),
      (∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ), N (r₁, e₁) (r₂, e₂) =
        if ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
          N (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none)
            (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none)
        else 0) →
      star (LC.final P VA VB φ) ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ N) *ᵥ
          LC.final P VA VB φ) =
        star (LC.history P VA VB φ s) ⬝ᵥ
          (((LC.slotOp P (LC.Ref k) VA VB s)ᴴ *
            ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *
            LC.slotOp P (LC.Ref k) VA VB s) *ᵥ LC.history P VA VB φ s) := by
    intro N hNS
    have hpost : (LC.postOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ))ᴴ *
        ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ N) *
        LC.postOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) =
        (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N := by
      simp only [LC.postOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, P.post_iso]
    have hmid : ∀ j : Fin P.L,
        (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j)ᴴ *
          ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *
          LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j =
          (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N := by
      intro j
      simp only [LC.midOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, P.mid_isometry j]
    have hstep_hist : ∀ t : ℕ, (s : ℕ) + 1 ≤ t → t ≤ P.L →
        star (LC.history P VA VB φ t) ⬝ᵥ (((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *ᵥ
            LC.history P VA VB φ t) =
          star (LC.history P VA VB φ ((s : ℕ) + 1)) ⬝ᵥ
            (((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ N) *ᵥ LC.history P VA VB φ ((s : ℕ) + 1)) := by
      intro t hst htL
      induction t, hst using Nat.le_induction with
      | base => rfl
      | succ t hst ih =>
        have ht : t < P.L := Nat.lt_of_succ_le htL
        rw [LC.history_succ P VA VB φ ht, inner_mulVec_conj, hmid ⟨t, ht⟩,
          inner_mulVec_conj, slotOp_adj_mul_of_supp P VA VB hA hB hst N hNS,
          ← Matrix.mulVec_mulVec, LC.blankProj_mulVec_history P VA VB φ le_rfl]
        exact ih (Nat.le_of_lt ht)
    rw [LC.final_def, inner_mulVec_conj, hpost, hstep_hist P.L s.isLt le_rfl,
      LC.history_succ P VA VB φ s.isLt, inner_mulVec_conj, hmid s, inner_mulVec_conj]
  have hSupp_av : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ),
      (refEnvRegs P.L k κ).avAt (Oreg s) M (r₁, e₁) (r₂, e₂) =
        if ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
          (refEnvRegs P.L k κ).avAt (Oreg s) M
            (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none)
            (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none)
        else 0 := by
    intro r₁ r₂ e₁ e₂
    have htr_get : ∀ (ref : LC.Ref k) (e : LowEnv P k κ),
        ((refEnvRegs P.L k κ).lens (Oreg s)).get
          (ref, fun j => if (j : ℕ) < (s : ℕ) + 1 then e j else none) =
        ((refEnvRegs P.L k κ).lens (Oreg s)).get (ref, e) := by
      intro ref e
      change (if (s : ℕ) < (s : ℕ) + 1 then e s else none).bind _ = (e s).bind _
      simp
    have hset_tr : ∀ (ref : LC.Ref k) (e : LowEnv P k κ) (v : TC.Dat k),
        ((refEnvRegs P.L k κ).lens (Oreg s)).set
          (ref, fun j : Fin P.L => if (j : ℕ) < (s : ℕ) + 1 then e j else none) v =
        (ref, fun j : Fin P.L => if (j : ℕ) < (s : ℕ) + 1 then
          (((refEnvRegs P.L k κ).lens (Oreg s)).set (ref, e) v).2 j else none) := by
      intro ref e v
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hjs : j = s
      · subst hjs; simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens, TC.Lens.pi,
          TC.Lens.snd]
      · simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens, TC.Lens.pi, TC.Lens.snd,
          Function.update_of_ne hjs]
    have hset_eq_iff : ∀ (v : TC.Dat k) (j : Fin P.L), (s : ℕ) + 1 ≤ (j : ℕ) →
        ((((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v).2 j =
          (((refEnvRegs P.L k κ).lens (Oreg s)).set (r₂, e₂) v).2 j ↔ e₁ j = e₂ j) := by
      intro v j hj
      have hjs : j ≠ s := fun h => by subst h; omega
      simp [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens, TC.Lens.pi, TC.Lens.snd,
        Function.update_of_ne hjs]
    cases hg1 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₁, e₁) with
    | none =>
      rw [(refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_left hg1]
      by_cases hcond : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
      · rw [if_pos hcond, (refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_left (by rw [htr_get, hg1])]
        cases hg2 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₂, e₂) with
        | none =>
          rw [if_pos rfl, if_pos ((htr_get r₂ e₂).trans hg2), hSupp r₁ r₂ e₁ e₂, if_pos hcond]
        | some u₂ =>
          rw [if_neg (by simp), if_neg (by rw [htr_get, hg2]; simp)]
      · rw [if_neg hcond]
        cases hg2 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₂, e₂) with
        | none => rw [if_pos rfl, hSupp r₁ r₂ e₁ e₂, if_neg hcond]
        | some u₂ => rw [if_neg (by simp)]
    | some u₁ =>
      cases hg2 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₂, e₂) with
      | none =>
        rw [(refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_right hg2, if_neg (by rw [hg1]; simp)]
        by_cases hcond : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
        · rw [if_pos hcond, (refEnvRegs P.L k κ).avAt_apply_of_get_eq_none_right (by rw [htr_get, hg2]),
            if_neg (by rw [htr_get, hg1]; simp)]
        · rw [if_neg hcond]
      | some u₂ =>
        rw [(refEnvRegs P.L k κ).avAt_apply_of_get hg1 hg2]
        by_cases hcond : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
        · rw [if_pos hcond,
            (refEnvRegs P.L k κ).avAt_apply_of_get (by rw [htr_get, hg1]) (by rw [htr_get, hg2])]
          by_cases hu : u₁ = u₂
          · rw [if_pos hu, if_pos hu]
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hset_tr r₁ e₁ v, hset_tr r₂ e₂ v]
            have h1 : ((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v =
                (r₁, (((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v).2) := rfl
            have h2 : ((refEnvRegs P.L k κ).lens (Oreg s)).set (r₂, e₂) v =
                (r₂, (((refEnvRegs P.L k κ).lens (Oreg s)).set (r₂, e₂) v).2) := rfl
            conv_lhs => rw [h1, h2]
            rw [hSupp, if_pos fun j hj => (hset_eq_iff v j hj).mpr (hcond j hj)]
          · rw [if_neg hu, if_neg hu]
        · rw [if_neg hcond]
          by_cases hu : u₁ = u₂
          · rw [if_pos hu]
            suffices h0 : ∑ v : TC.Dat k,
                M (((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v)
                  (((refEnvRegs P.L k κ).lens (Oreg s)).set (r₂, e₂) v) = 0 by
              rw [h0, mul_zero]
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [hSupp, if_neg]
            intro hall; apply hcond; intro j hj; exact (hset_eq_iff v j hj).mp (hall j hj)
          · rw [if_neg hu]
  dsimp only
  rw [hcancel M hSupp, hcancel _ hSupp_av,
    slotOp_conjTranspose_mul_avAt P S pA ηA pB ηB r θ s M hM]

/-- **Plan `fresh_halves_mixed`**: in the purified output `LC.final` of isometric regime-1 boxes,
the reduced state of an untouched fresh half `O_s` (on the `P`- or `C`-tagged sector at slot `s`)
is maximally mixed: `ρ_{O_s} = (n⁻¹ · Tr ρ_{O_s}) • 1` (equal to `(2^k : ℂ)⁻¹ • 1` once normalized
by the tag probability). -/
theorem fresh_halves_mixed (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) (s : Fin P.L) (isRet : Bool)
    (φ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let v := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso φ
    freshReducedState P s isRet v =
      ((2 ^ k : ℂ)⁻¹ * (freshReducedState P s isRet v).trace) • (1 : CMatrix (TC.Dat k)) := by
  dsimp only
  set v := LC.final P (LC.boxA1 S pA ηA θ).iso (LC.boxB1 S pB ηB r θ).iso φ
  let tagProj := if isRet then tagCProjEnv P k κ s else tagPProjEnv P k κ s
  have hcomm : ∀ A : CMatrix (TC.Dat k), Commute tagProj ((refEnvRegs P.L k κ).op1 (Oreg s) A) := by
    intro A; cases isRet
    · exact tagPProjEnv_commute_op1 P s (Oreg s) A
    · exact tagCProjEnv_commute_op1 P s (Oreg s) A
  have habs : tagProj * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = tagProj := by
    cases isRet
    · exact tagPProjEnv_mul_op1_slotOut_one P s
    · exact tagCProjEnv_mul_op1_slotOut_one P s
  ext b a
  have htr_entry : freshReducedState P s isRet v b a =
      (Matrix.single a b (1 : ℂ) * freshReducedState P s isRet v).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [htr_entry, trace_mul_freshReducedState P s isRet v (Matrix.single a b 1)]
  let M := tagProj * (refEnvRegs P.L k κ).op1 (Oreg s) (Matrix.single a b 1)
  have hSupp : ∀ (r₁ r₂ : LC.Ref k) (e₁ e₂ : LowEnv P k κ), M (r₁, e₁) (r₂, e₂) =
      if ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j then
        M (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none)
          (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none)
      else 0 := by
    intro r₁ r₂ e₁ e₂
    have hM_eq : ∀ (ea eb : LowEnv P k κ),
        M (r₁, ea) (r₂, eb) =
          (if (if isRet then isSlotTagC P s (ea s) else isSlotTagP P s (ea s)) then 1 else 0) *
          (refEnvRegs P.L k κ).op1 (Oreg s) (Matrix.single a b 1) (r₁, ea) (r₂, eb) := by
      intro ea eb
      have hdiag : tagProj = Matrix.diagonal fun q =>
          if (if isRet then isSlotTagC P s (q.2 s) else isSlotTagP P s (q.2 s)) then (1 : ℂ) else 0 := by
        cases isRet <;> rfl
      show (tagProj * _) _ _ = _
      rw [hdiag, Matrix.diagonal_mul]
    rw [hM_eq, hM_eq]
    simp only [TC.Regs.op1, TC.Lens.op_apply,
      show (if (s : ℕ) < (s : ℕ) + 1 then e₁ s else none) = e₁ s by simp]
    cases hg1 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₁, e₁) with
    | none =>
      have hg1' : ((refEnvRegs P.L k κ).lens (Oreg s)).get
          (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none) = none := by
        change (if (s : ℕ) < (s : ℕ) + 1 then e₁ s else none).bind
          (TC.HasData.outField (k := k)).get = none
        rw [if_pos (Nat.lt_succ_self _)]
        exact hg1
      rw [TC.Lens.link_of_get_left_eq_none hg1, TC.Lens.link_of_get_left_eq_none hg1']
      simp
    | some v₁ =>
      cases hg2 : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r₂, e₂) with
      | none =>
        have hg2' : ((refEnvRegs P.L k κ).lens (Oreg s)).get
            (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none) = none := by
          change (if (s : ℕ) < (s : ℕ) + 1 then e₂ s else none).bind
            (TC.HasData.outField (k := k)).get = none
          rw [if_pos (Nat.lt_succ_self _)]
          exact hg2
        rw [TC.Lens.link_of_get_right_eq_none hg2, TC.Lens.link_of_get_right_eq_none hg2']
        simp
      | some v₂ =>
        have hg1' : ((refEnvRegs P.L k κ).lens (Oreg s)).get
            (r₁, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none) = some v₁ := by
          change (if (s : ℕ) < (s : ℕ) + 1 then e₁ s else none).bind
            (TC.HasData.outField (k := k)).get = some v₁
          rw [if_pos (Nat.lt_succ_self _)]
          exact hg1
        have hg2' : ((refEnvRegs P.L k κ).lens (Oreg s)).get
            (r₂, fun j => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none) = some v₂ := by
          change (if (s : ℕ) < (s : ℕ) + 1 then e₂ s else none).bind
            (TC.HasData.outField (k := k)).get = some v₂
          rw [if_pos (Nat.lt_succ_self _)]
          exact hg2
        rw [TC.Lens.link_of_get hg1 hg2, TC.Lens.link_of_get hg1' hg2']
        by_cases hcond : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
        · rw [if_pos hcond]
          have hiff : ((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v₂ = (r₂, e₂) ↔
              ((refEnvRegs P.L k κ).lens (Oreg s)).set
                (r₁, fun j : Fin P.L => if (j : ℕ) < (s : ℕ) + 1 then e₁ j else none) v₂ =
                (r₂, fun j : Fin P.L => if (j : ℕ) < (s : ℕ) + 1 then e₂ j else none) := by
            constructor
            · intro hs1
              have hf : r₁ = r₂ := congrArg Prod.fst hs1
              refine Prod.ext hf ?_
              funext j
              by_cases hj : (j : ℕ) < (s : ℕ) + 1
              · simp only [hj, if_true]
                have := congrFun (congrArg Prod.snd hs1) j
                by_cases hjs : j = s
                · subst hjs; simpa [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                    TC.Lens.pi, TC.Lens.snd] using this
                · simpa [hj, show j ≤ s by omega, refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                    TC.Lens.pi, TC.Lens.snd, Function.update_of_ne hjs] using this
              · have hnjs : ¬(j ≤ s) := by omega
                simp [hj, hnjs, refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                  TC.Lens.pi, TC.Lens.snd,
                  Function.update_of_ne (show j ≠ s from fun h => by subst h; omega)]
            · intro hs2
              have hf : r₁ = r₂ := congrArg Prod.fst hs2
              refine Prod.ext hf ?_
              funext j
              by_cases hj : (j : ℕ) < (s : ℕ) + 1
              · have hjs_le : j ≤ s := by omega
                have := congrFun (congrArg Prod.snd hs2) j
                by_cases hjs : j = s
                · subst hjs; simpa [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                    TC.Lens.pi, TC.Lens.snd] using this
                · simpa [hj, hjs_le, refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                    TC.Lens.pi, TC.Lens.snd, Function.update_of_ne hjs] using this
              · have hej := hcond j (Nat.le_of_not_lt hj)
                simpa [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
                  TC.Lens.pi, TC.Lens.snd,
                  Function.update_of_ne (show j ≠ s from fun h => by subst h; omega)] using hej
          by_cases hs1 : ((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v₂ = (r₂, e₂)
          · rw [if_pos hs1, if_pos (hiff.mp hs1)]
          · rw [if_neg hs1, if_neg (fun hs2 => hs1 (hiff.mpr hs2))]
        · have hns1 : ((refEnvRegs P.L k κ).lens (Oreg s)).set (r₁, e₁) v₂ ≠ (r₂, e₂) := by
            intro hs1; apply hcond; intro j hj
            have hjs : j ≠ s := fun h => by subst h; omega
            have := congrFun (congrArg Prod.snd hs1) j
            simpa [refEnvRegs, TC.Regs.refEnv, TC.refEnvLens, TC.slotOutLens,
              TC.Lens.pi, TC.Lens.snd, Function.update_of_ne hjs] using this
          rw [if_neg hcond, if_neg hns1, Option.elim_none, mul_zero]
  have hM : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * M * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = M := by
    calc (refEnvRegs P.L k κ).op1 (Oreg s) 1 *
            (tagProj * (refEnvRegs P.L k κ).op1 (Oreg s) (Matrix.single a b 1)) *
            (refEnvRegs P.L k κ).op1 (Oreg s) 1
        = tagProj * ((refEnvRegs P.L k κ).op1 (Oreg s) 1 *
            (refEnvRegs P.L k κ).op1 (Oreg s) (Matrix.single a b 1) *
            (refEnvRegs P.L k κ).op1 (Oreg s) 1) := by
          rw [← Matrix.mul_assoc, (hcomm 1).eq.symm]
          simp only [Matrix.mul_assoc]
      _ = M := by
          rw [← (refEnvRegs P.L k κ).op1_mul, ← (refEnvRegs P.L k κ).op1_mul, Matrix.one_mul,
            Matrix.mul_one]
  change star v ⬝ᵥ (((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ M) *ᵥ v) = _
  rw [fresh_expect_eq_avAt P S hpA hηA hpB hηB hr θ s M hSupp hM φ]
  have hav_eq : (refEnvRegs P.L k κ).avAt (Oreg s) M =
      ((if a = b then (2 ^ k : ℂ)⁻¹ else 0)) •
        (tagProj * (refEnvRegs P.L k κ).op1 (Oreg s) 1) := by
    rw [(refEnvRegs P.L k κ).avAt_mul_left hcomm, (refEnvRegs P.L k κ).avAt_op1,
      Matrix.mul_smul, habs]
    have htr : (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab]
        exact Finset.sum_eq_zero fun x _ => if_neg fun h => hab (h.1.trans h.2.symm)
    rw [htr]
    split_ifs <;> simp [div_eq_inv_mul]
  rw [hav_eq, Matrix.kronecker_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← trace_mul_freshReducedState P s isRet v 1, Matrix.one_mul]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

end FreshHalves

end

end Indefinite.LApp
